-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.exists_regular_tail
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:52:00.777069+00:00
-- url     : https://prove2.me/submissions/42d2b43c-c9c3-45a0-a038-e4fb01de7a3b

import Mathlib.RingTheory.Depth.Rees
import Definitions.hex_c3.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterExtension

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.exists_regular_tail`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.residueModule from Definitions.hex_c3.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterExtension

open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence Submodule IsLocalRing

namespace WeilConjectures.PoincareDuality.TraceFK
open private residueModule from Definitions.hex_c3.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterExtension

universe u

private lemma maximalIdeal_smul_lt_top {R M : Type u} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Nontrivial M] : maximalIdeal R • (⊤ : Submodule R M) < ⊤ :=
  lt_top_iff_ne_top.mpr
    (top_ne_ideal_smul_of_le_jacobson_annihilator (maximalIdeal_le_jacobson _)).symm

private lemma ext_subsingleton_of_shortExact {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)}
    (hs : S.ShortExact) (i : ℕ)
    (h₁ : Subsingleton (Ext N S.X₂ i)) (h₂ : Subsingleton (Ext N S.X₁ (i + 1))) :
    Subsingleton (Ext N S.X₃ i) := by
  have z₁ := AddCommGrpCat.isZero_of_iff_subsingleton.mpr h₁
  have z₂ := AddCommGrpCat.isZero_of_iff_subsingleton.mpr h₂
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    ((Ext.covariant_sequence_exact₃' N hs) i (i + 1) rfl)
    (z₁.eq_zero_of_src _) (z₂.eq_zero_of_tgt _)

private lemma support_residueModule (R : Type u) [CommRing R] [IsLocalRing R] :
    Module.support R (residueModule R) = PrimeSpectrum.zeroLocus (maximalIdeal R) := by
  change Module.support R (R ⧸ maximalIdeal R) = _
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]

private lemma ext_quotSMulTop {R M : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] {x : R} (hreg : IsSMulRegular M x) (i : ℕ)
    (h₁ : Subsingleton (Ext (residueModule R) (ModuleCat.of R M) i))
    (h₂ : Subsingleton (Ext (residueModule R) (ModuleCat.of R M) (i + 1))) :
    Subsingleton (Ext (residueModule R) (ModuleCat.of R (QuotSMulTop x M)) i) := by
  exact ext_subsingleton_of_shortExact (residueModule R)
    (S := ModuleCat.smulShortComplex (ModuleCat.of R M) x) hreg.smulShortComplex_shortExact i h₁ h₂

/-- Depth drops by at most one modulo a regular element -/
theorem _root_.solution {R M : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x)
    (rs : List R) (hm : ∀ y ∈ rs, y ∈ maximalIdeal R) (hrs : IsRegular M rs)
    (n : ℕ) (hlen : n + 1 ≤ rs.length) :
    ∃ ys : List R, ys.length = n ∧ (∀ y ∈ ys, y ∈ maximalIdeal R) ∧
      IsRegular (QuotSMulTop x M) ys := by
  have : Nontrivial M := hrs.nontrivial
  have : Nontrivial (QuotSMulTop x M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
  have hF := maximalIdeal_smul_lt_top (R := R) (M := M)
  have hQ := maximalIdeal_smul_lt_top (R := R) (M := QuotSMulTop x M)
  have hExt (i : ℕ) (hi : i < rs.length) :
      Subsingleton (Ext (residueModule R) (ModuleCat.of R M) i) :=
    ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal R) (residueModule R)
      (support_residueModule R).subset (ModuleCat.of R M) hF rs hm hrs i hi
  exact ModuleCat.exists_isRegular_of_exists_subsingleton_ext (maximalIdeal R) n
    (ModuleCat.of R (QuotSMulTop x M)) hQ (residueModule R) (support_residueModule R)
    (fun i hi ↦ ext_quotSMulTop hreg i (hExt i (by omega)) (hExt (i + 1) (by omega)))

end WeilConjectures.PoincareDuality.TraceFK

end
