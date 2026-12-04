-- Prove2me | solution 1 for GlobalTheory.Published.FlathFactorisation.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:02:48.351504+00:00
-- url     : https://prove2.me/submissions/a9441d55-e8eb-4b06-a505-2c44e5a18be6

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Theorems.hex_bc.hex_ef.Thm_GlobalTheory_Published_FlathFactorisation_isIsotypic_of_uEquiv
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_42.hex_23.Thm_GlobalTheory_AutMult_IsFactorisation_hasCompPl
import Theorems.hex_48.hex_09.Thm_GlobalTheory_AutMult_IsFinInf_uEquiv
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_AutMult_IsIsotypic_uEquiv
import Theorems.hex_1d.hex_03.Thm_GlobalTheory_AutMult_IsTensorMap_uEquiv
import Theorems.hex_d0.hex_3b.Thm_GlobalTheory_AutMult_continuous_embPl
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.AutMult
open Formalism.MainNotions.KudlaSiegelWeil (Restr)
open Formalism.MainNotions.SchurIrreducible (Pl)
open GlobalTheory.PRep (IsAdmissible fixed)
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.Published
open GlobalTheory.Published.FlathFactorisation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {π : GAd σ J →* (H →L[ℂ] H)} {π' : GAd σ J →* (H' →L[ℂ] H')}
namespace GlobalTheory.Published.FlathFactorisation
theorem _root_.solution (hπ : IsIrrUnitary π) (e : UEquiv π' π) {R R' : ∀ v, IrrU (GPl σ J v)} {ξ : ∀ v, (R v).H}
    {ξ' : ∀ v, (R' v).H} {B : (∀ v, (R v).H) → H} {B' : (∀ v, (R' v).H) → H'}
    (h : IsFactorisation σ J (fun v => (R v).π) ξ π B) (h' : IsFactorisation σ J (fun v => (R' v).π) ξ' π' B')
    (v : Pl F) : UEquiv (R v).π (R' v).π :=
  haveI := hπ.complete
  haveI := hπ.irred.1
  IsIsotypic.uEquiv (R v).isIrr (R' v).isIrr (isUnitaryRep_comp hπ.unitary (continuous_embPl σ J v)) (h.hasCompPl v)
    (isIsotypic_of_uEquiv (e.comp _) (h'.hasCompPl v))
end GlobalTheory.Published.FlathFactorisation
