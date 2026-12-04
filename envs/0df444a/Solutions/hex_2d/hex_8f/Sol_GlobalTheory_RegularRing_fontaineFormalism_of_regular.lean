-- Prove2me | solution 1 for GlobalTheory.RegularRing.fontaineFormalism_of_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T12:11:03.14118+00:00
-- url     : https://prove2.me/submissions/d09486bd-7559-49a4-95dd-60169963b346

import Mathlib
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismTensorEquiv
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfFixed
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Theorems.hex_5e.hex_da.Thm_GlobalTheory_RegularRing_formalismFor
import Theorems.hex_d7.hex_22.Thm_GlobalTheory_RegularRing_isDomain_of_tied
import Theorems.hex_e1.hex_05.Thm_GlobalTheory_RegularRing_fracInv
import Theorems.hex_5a.hex_b9.Thm_GlobalTheory_RegularRing_lineUnit
import Theorems.hex_15.hex_f0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CrystallineSubrepresentation_fontaineFormalism_iff
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_MemLoc_FitsEx_exists_fits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RegularRing
namespace GlobalTheory.RegularRing
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P)
    (h : ∀ C : GlobalTheory.Per.Core l, C.TensorInj ∧ C.Regular) (hs : GlobalTheory.Per.IsStd P AI) :
    FontaineFormalism l P := by
  obtain ⟨T⟩ := hs
  obtain ⟨C, hfit⟩ := GlobalTheory.MemLoc.FitsEx.exists_fits l P AI T
  rw [fontaineFormalism_iff]
  intro K LL
  haveI := LL.2
  haveI := isDomain_of_tied T K
  exact formalismFor (P.PD K) ↥LL.1 (fracInv hfit (h C).1 K) (lineUnit hfit (h C).2 K)
end GlobalTheory.RegularRing
