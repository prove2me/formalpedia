-- Prove2me | solution 1 for GlobalTheory.Cut.ShaBound.mk_mem_Sha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:19:21.901197+00:00
-- url     : https://prove2.me/submissions/2c1ad26c-d6f5-480a-bd0b-84c761215195

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Theorems.hex_10.hex_6d.Thm_GlobalTheory_Cut_ShaBound_conj_mem_Dec
import Theorems.hex_fb.hex_dd.Thm_GlobalTheory_Cut_ShaBound_coc_conj
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.ShaBound
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] (Dd : LData F Ω l) (e : ℤ) (A : Places F Ω)
variable {Dd e A}
namespace GlobalTheory.Cut.ShaBound
theorem _root_.solution (z : ↥(Z1 (qzTw Dd e))) (hz : LocTriv Dd e A (infl Dd e z)) :
    Submodule.Quotient.mk z ∈ Sha Dd e := by
  refine (Submodule.mem_iInf _).2 fun v => ?_
  refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_coboundaries1 _ _).2 ?_)
  obtain ⟨m, hm⟩ := hz.2.2 v.1 (by rw [← Dd.hS]; exact v.2)
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isPlaceOver (F := F) (A.2 v.1) (Dd.hA v)
  refine ⟨twG Dd e g m - infl Dd e z g, fun σ => ?_⟩
  have h1 : (σ : G F Ω) ∈ Dec (F := F) (g • A.1 v.1) := by rw [hg]; exact σ.2
  have h2 := coc_conj _ _ hz.1.2 g _ m (hm _ (conj_mem_Dec h1))
  have h3 : g * (g⁻¹ * σ * g) * g⁻¹ = σ := by group
  rw [h3] at h2
  exact h2
end GlobalTheory.Cut.ShaBound
