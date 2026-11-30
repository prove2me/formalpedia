-- Prove2me | solution 1 for GlobalTheory.SelAssemble.isLocalRing_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:07.227725+00:00
-- url     : https://prove2.me/submissions/d4ca71a8-3a2d-49cb-ae24-3064b0609504

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_33.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfFinite
import Definitions.hex_b6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerTheoremOfLocalComponents
import Theorems.hex_2a.hex_da.Thm_GlobalTheory_SelMatrixCompare_maxLam_isMaximal
import Theorems.hex_6b.hex_a9.Thm_GlobalTheory_SelMatrixCompare_maxLam_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelAssemble
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
  (i : X.Tw) (M : ℕ) (ι : Type) [Fintype ι]
namespace GlobalTheory.SelAssemble
theorem _root_.solution : IsLocalRing (abelian₂ X i M ι) := by
  refine IsLocalRing.of_unique_max_ideal ⟨_, SelMatrixCompare.maxLam_isMaximal X i M ι, fun m hm => ?_⟩
  exact ((SelMatrixCompare.maxLam_isMaximal X i M ι).eq_of_le hm.ne_top (SelMatrixCompare.maxLam_le X i M ι m)).symm
end GlobalTheory.SelAssemble
