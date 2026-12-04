-- Prove2me | solution 1 for GlobalTheory.Published.CharAboveModel.jumps_absPow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:16:21.066157+00:00
-- url     : https://prove2.me/submissions/fff1d98f-a3c9-4f03-8ce2-d5c280553df2

import Mathlib
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_79.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCharacterRatio
import Definitions.hex_5e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNeZeroMemJumpTypeTwo
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
import Theorems.hex_9b.hex_20.Thm_GlobalTheory_Published_CharAboveModel_conclusion_absPow
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_31.hex_b9.Thm_GlobalTheory_Pst_IsJumpsAt_count_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.HeckeGal.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CharAboveModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Published.CharAboveModel
theorem _root_.solution [IsAlgClosure E Ω] (P : LocPrime l) (AI : LocAinf l P) (hT : Nonempty (LocTied l P AI))
    (ι : Qbar l ≃+* ℂ) (art : Ideles E →* Gab E Ω) (ha : IsGlobalArtin art) (m : ℕ) (μ : G E Ω →* (Qbar l)ˣ)
    (hμ : Continuous μ) (h : IsLAdicOf art ι (absPow E m) (fun _ => (m : ℤ)) μ) (A : ValuationSubring Ω)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O)
    (τ : E →+* Qbar l) (J : Multiset ℤ) (hJ : IsJumpsAt P Bw ((rk1 μ).comp (Dec (F := E) A).subtype) τ J) :
    J = {-(m : ℤ)} := by
  obtain ⟨L, r', hM, -, τ', hτ, hc⟩ := hJ
  have h1 := (conclusion_absPow P AI hT ι art ha m μ hμ h A O Bw).2.2.2 τ L τ' hτ
  ext a
  exact_mod_cast (hc a).trans (IsJumpsAt.count_eq P hM hτ h1 a).symm
end GlobalTheory.Published.CharAboveModel
