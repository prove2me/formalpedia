-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.exists_open_spans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:47.538226+00:00
-- url     : https://prove2.me/submissions/db481adb-6a36-424e-a5fe-88a6d70ce695

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Theorems.hex_fa.hex_27.Thm_GlobalTheory_ZH_GlobalGen_div_pow_mem_of_div
import Theorems.hex_b9.hex_69.Thm_GlobalTheory_ZH_DualLattice_dotDual_span_rows


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
open DualLattice RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {J : Type} [Fintype J] [DecidableEq J]
  (EE : M.Lat J) {Γ : Type} (t : Γ → Ω)
variable {t}
namespace GlobalTheory.ZH.GlobalGen
theorem _root_.solution [Finite Γ] {A : Type} [Finite A] {a : ℕ} {G : A → J → Ω} {z : M.Z} {x : Γ}
    (hx : M.Div t x z) (h : dualAt EE z ≤ Submodule.span (M.O z) (Set.range fun k j => G k j / t x ^ a)) :
    ∃ U : Set M.Z, IsOpen U ∧ z ∈ U ∧ ∀ z' ∈ U, Spans EE t a G z' := by
  have := Fintype.ofFinite A
  obtain ⟨U, b, hU, hdet, hb⟩ := EE.loc z
  have hB : b * (b⁻¹ᵀ)ᵀ = 1 := by rw [transpose_transpose, mul_nonsing_inv _ (Ne.isUnit hdet)]
  have hD : ∀ z' ∈ U, dualAt EE z' = Submodule.span (M.O z') (Set.range (b⁻¹ᵀ)) := fun z' hz' => by
    rw [dualAt, hb z' hz', dotDual_span_rows _ hB]
  have h1 : ∀ l, ∃ c : A → M.O z, ∑ k, c k • (fun j => G k j / t x ^ a) = b⁻¹ᵀ l := fun l =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (h (by rw [hD z hU]; exact Submodule.subset_span ⟨l, rfl⟩))
  choose c hc using h1
  refine ⟨(U ∩ {z' | M.Div t x z'}) ∩ ⋂ l, ⋂ k, {z' | (c l k : Ω) ∈ M.O z'},
    (U.isOpen.inter (M.isOpen_setOf_div t x)).inter
      (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun k => M.isOpen_setOf_mem_O _),
    ⟨⟨hU, hx⟩, Set.mem_iInter.2 fun l => Set.mem_iInter.2 fun k => (c l k).2⟩, ?_⟩
  rintro z' ⟨⟨hU', hx'⟩, hc'⟩ y hy
  rw [hD z' hU', Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  rw [← hc l]
  refine Submodule.sum_mem _ fun k _ => ?_
  exact Submodule.smul_mem _ (⟨c l k, Set.mem_iInter.1 (Set.mem_iInter.1 hc' l) k⟩ : M.O z')
    (div_pow_mem_of_div hx' hy.1 (Submodule.subset_span ⟨k, rfl⟩))
end GlobalTheory.ZH.GlobalGen
