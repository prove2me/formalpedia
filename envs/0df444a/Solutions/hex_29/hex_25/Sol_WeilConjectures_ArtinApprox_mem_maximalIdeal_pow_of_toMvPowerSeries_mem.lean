-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.mem_maximalIdeal_pow_of_toMvPowerSeries_mem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:09.749591+00:00
-- url     : https://prove2.me/submissions/721dd85b-4661-470f-949d-2637332519ca

import Mathlib
import Definitions.hex_ce.hex_79.Def_WeilConjectures_ArtinApprox_AlgPSHeavy4
import Definitions.hex_f2.hex_26.Def_WeilConjectures_Etale_HenselNoethPairHeavy
import Theorems.hex_53.hex_a6.Thm_RingHom_IsIndEtale_flat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.mem_maximalIdeal_pow_of_toMvPowerSeries_mem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section AlgPS

variable (K : Type u) [Field K] (n : ℕ)

/-- $\iota(a)\in(x)^k$ implies $a\in\mathfrak m^k$ -/
theorem _root_.solution {k : ℕ} {a : AlgPS K n}
    (ha : toMvPowerSeries K n a ∈
      Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ k) :
    a ∈ maximalIdeal (AlgPS K n) ^ k := by
  let I := idealOfVars (Fin n) K
  let H := AlgPS K n
  let c := algebraicHenselizationCounit (henselizationQuotientMap I)
  have hc : c.comp (algebraMap _ H) = Ideal.Quotient.mk I :=
    (algebraicHenselizationCounit_comp_algebraMap _).trans (RingHom.id_comp _)
  have hker : RingHom.ker c = I.map (algebraMap _ H) := algebraicHenselizationCounit_quotient_ker I
  have hflat : Module.Flat (MvPolynomial (Fin n) K) H :=
    RingHom.flat_algebraMap_iff.mp (algebraicHenselization_isIndEtale _).flat
  obtain ⟨p, hp⟩ := (WeilConjectures.Etale.HenselNoeth.levelwise I c hc hker k).1 a
  rw [← maximalIdeal_algPS] at hp
  have h1 : toMvPowerSeries K n (a - algebraMap _ H p) ∈
      Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ k := by
    rw [← map_maximalIdeal_pow]
    exact Ideal.mem_map_of_mem _ hp
  rw [map_sub, toMvPowerSeries_algebraMap] at h1
  have h1' := sub_mem ha h1
  rw [sub_sub_cancel] at h1'
  have h2 : p ∈ I ^ k := by
    rw [mem_pow_idealOfVars_iff']
    intro d hd
    rw [← MvPolynomial.coeff_coe]
    exact pow_span_X_le_vanishBelow k h1' d hd
  have h3 : algebraMap _ H p ∈ maximalIdeal H ^ k := by
    rw [maximalIdeal_algPS, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ h2
  have := add_mem hp h3
  rwa [sub_add_cancel] at this

end AlgPS

end WeilConjectures.ArtinApprox
end

end
