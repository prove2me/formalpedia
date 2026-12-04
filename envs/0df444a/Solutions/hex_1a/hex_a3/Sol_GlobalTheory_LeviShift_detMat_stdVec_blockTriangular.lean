-- Prove2me | solution 1 for GlobalTheory.LeviShift.detMat_stdVec_blockTriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:06:35.15054+00:00
-- url     : https://prove2.me/submissions/79fc27df-681f-4c46-b4e0-6503713c3bd5

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_d6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsAUnit
import Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModulusCharacterProductEqAbsDet
import Theorems.hex_4a.hex_e3.Thm_GlobalTheory_LeviShift_detMat_stdVec_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.LeviShift
noncomputable section
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.LeviShift
variable {D : D7} {V : HSp D} (Φ : WittFrame V)
namespace GlobalTheory.LeviShift
theorem _root_.solution (j : Fin (wittIndex V)) (p : PA Φ.flag0) :
    (detMat Φ D.sp.cm (AF D.host.F) (stdVec j) p).BlockTriangular id := by
  intro a b hba
  rw [detMat_stdVec_apply]
  apply Φ.coef_eq_zero
  have he : GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.coordR V (AF D.host.F) (Φ.e b.1) ∈
      GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.extSub (F := D.host.F) V (AF D.host.F) (Φ.flag0.X b.1.succ) :=
    coordR_mem V _ (Submodule.subset_span ⟨b.1, Nat.lt_succ_self _, rfl⟩)
  have h1 := mem_parab_iff_maps.1 (IsoFlag.mem_par.1 p.2 b.1.succ) _ he
  have hle : b.1.succ ≤ a.1.castSucc := by
    have : b.1.val < a.1.val := hba
    rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.coe_castSucc]; omega
  exact Submodule.span_mono (Set.image_mono (Φ.flag0.strictMono.monotone hle)) h1
end GlobalTheory.LeviShift
