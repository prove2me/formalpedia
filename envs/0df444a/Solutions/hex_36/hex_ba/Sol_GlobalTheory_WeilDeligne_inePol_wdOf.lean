-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.inePol_wdOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:10:43.453784+00:00
-- url     : https://prove2.me/submissions/0a012a1c-3ca5-4025-831e-cd77dfed7295

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_d7.hex_bf.Thm_GlobalTheory_WeilDeligne_charPol_wdOf
import Theorems.hex_4b.hex_bb.Thm_GlobalTheory_WeilDeligne_IsMonodromy_charPol_wdOf
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {r : G E Ω →* GL n (Qbar l)}
variable (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Qbar l ≃+* ℂ)
  (hr : Continuous fun g => (r g : Matrix n n (Qbar l)))
include hr
namespace GlobalTheory.WeilDeligne
theorem _root_.solution {σ : G E Ω} (hσ : σ ∈ Ine (F := E) A) :
    (r σ : Matrix n n (Qbar l)).charpoly.map ι.toRingHom = (wdOf h hl ι r).inePol σ := by
  rw [WD.inePol_of_mem_Ine _ hσ, charPol_wdOf hl ι hr, coe_ineIncl]
end GlobalTheory.WeilDeligne
