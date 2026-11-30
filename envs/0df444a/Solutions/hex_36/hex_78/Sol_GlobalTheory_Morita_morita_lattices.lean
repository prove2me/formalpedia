-- Prove2me | solution 1 for GlobalTheory.Morita.morita_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:10:10.029879+00:00
-- url     : https://prove2.me/submissions/67e43b8d-715d-407f-a112-723936a7c44a

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
import Theorems.hex_54.hex_fc.Thm_GlobalTheory_Morita_MatrixUnits_map_toPi
import Theorems.hex_19.hex_ab.Thm_GlobalTheory_Morita_MatrixUnits_smul_mem_iff
import Theorems.hex_8a.hex_4d.Thm_GlobalTheory_Morita_MatrixUnits_map_mem_iff
import Theorems.hex_6f.hex_33.Thm_GlobalTheory_Morita_MatrixUnits_isStable_span_image
import Theorems.hex_0e.hex_16.Thm_GlobalTheory_Morita_MatrixUnits_cornerPart_span_image
import Theorems.hex_bc.hex_c2.Thm_GlobalTheory_Morita_MatrixUnits_length_quotient
import Theorems.hex_97.hex_00.Thm_GlobalTheory_Morita_MatrixUnits_fg_iff
import Theorems.hex_ea.hex_5c.Thm_GlobalTheory_Morita_MatrixUnits_dense_iff
import Theorems.hex_85.hex_6b.Thm_GlobalTheory_Morita_MatrixUnits_toPi_E_std
import Theorems.hex_86.hex_98.Thm_GlobalTheory_Morita_span_eq_top_iff_dense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe w
open GlobalTheory GlobalTheory.Morita
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
open MatrixUnits
namespace GlobalTheory.Morita
theorem _root_.solution (U : MatrixUnits R N ι) (a : ι) {σ : R →+* R} (F : N →ₛₗ[σ] N)
    (hF : ∀ i j x, F (U.E i j x) = U.E i j (F x)) :
    (∀ i j x, U.toPi a (U.E i j x) = Pi.single i (U.toPi a x j)) ∧
    (∀ L : Submodule R N, U.IsStable L → U.spread a (U.cornerPart a L) = L) ∧
    (∀ L₀ : Submodule R (U.corner a), U.IsStable (U.spread a L₀) ∧ U.cornerPart a (U.spread a L₀) = L₀) ∧
    (∀ L : Submodule R N, U.IsStable L →
      Nonempty (L ≃ₗ[R] (ι → U.cornerPart a L)) ∧
      L.map (U.toPi a).toLinearMap = Submodule.pi Set.univ fun _ => U.cornerPart a L) ∧
    (∀ x, U.toPi a (F x) = fun i => U.cornerMap F a hF (U.toPi a x i)) ∧
    (∀ L : Submodule R N, U.IsStable L →
      ((∀ x ∈ L, F x ∈ L) ↔ ∀ y ∈ U.cornerPart a L, U.cornerMap F a hF y ∈ U.cornerPart a L) ∧
      U.IsStable (Submodule.span R (F '' L)) ∧
      U.cornerPart a (Submodule.span R (F '' L)) = Submodule.span R (U.cornerMap F a hF '' U.cornerPart a L)) ∧
    (∀ L L' : Submodule R N, U.IsStable L → U.IsStable L' →
      (∀ r : R, (∀ x ∈ L, r • x ∈ L') ↔ ∀ y ∈ U.cornerPart a L, r • y ∈ U.cornerPart a L') ∧
      Module.length R (L ⧸ L'.comap L.subtype) =
        Fintype.card ι * Module.length R (U.cornerPart a L ⧸ (U.cornerPart a L').comap (U.cornerPart a L).subtype)) ∧
    (∀ i j x, U.toPi a (U.E i j x) = (stdUnits (R := R) (U.corner a)).E i j (U.toPi a x)) ∧
    (∀ L : Submodule R N, U.IsStable L →
      (L.FG ↔ (U.cornerPart a L).FG) ∧
      ((∀ x : N, ∃ r ∈ nonZeroDivisors R, r • x ∈ L) ↔
        ∀ y : U.corner a, ∃ r ∈ nonZeroDivisors R, r • y ∈ U.cornerPart a L)) ∧
    (∀ (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K] [Module K N] [IsScalarTower R K N]
      (L : Submodule R N), Submodule.span K (L : Set N) = ⊤ ↔ ∀ x : N, ∃ r ∈ nonZeroDivisors R, r • x ∈ L) ∧
    (∃ e : {G : N →ₛₗ[σ] N // ∀ i j x, G (U.E i j x) = U.E i j (G x)} ≃ (U.corner a →ₛₗ[σ] U.corner a),
      ∀ G, e G = U.cornerMap G.1 a G.2) ∧
    (∀ (M : Type w) [AddCommGroup M] [Module R M],
      ∃ e : (stdUnits (R := R) (ι := ι) M).corner a ≃ₗ[R] M, ∀ v, e v = (v : ι → M) a) :=
  ⟨fun i j x => U.toPi_E a i j x, fun _ hL => U.spread_cornerPart hL a,
    fun L₀ => ⟨U.spread_isStable a L₀, U.cornerPart_spread a L₀⟩,
    fun _ hL => ⟨⟨U.partEquiv hL a⟩, U.map_toPi hL a⟩, fun x => U.toPi_map F a hF x,
    fun _ hL => ⟨U.map_mem_iff F a hF hL, U.isStable_span_image F hF hL, U.cornerPart_span_image F a hF hL⟩,
    fun _ _ hL hL' => ⟨fun r => U.smul_mem_iff hL hL' a r, U.length_quotient hL hL' a⟩,
    fun i j x => U.toPi_E_std a i j x, fun _ hL => ⟨U.fg_iff hL a, U.dense_iff hL a⟩,
    fun K _ _ _ _ _ L => span_eq_top_iff_dense K L, ⟨U.semilinearEquiv a, fun _ => rfl⟩,
    fun M _ _ => ⟨stdCornerEquiv M a, fun _ => rfl⟩⟩
end GlobalTheory.Morita
