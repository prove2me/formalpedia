-- Prove2me | solution 1 for Formalism.L2.SG.SupportG.lemmaG2_of_supportProposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:05.941643+00:00
-- url     : https://prove2.me/submissions/cd1b2e25-ff37-4812-958d-ea97af02fea1

import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SupportG
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.SupportG
theorem _root_.solution {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    {Y : TermTie D} {X : ∀ u u' : D.what₂.Word, TermLoc D Y δ M u u'} {cN : D.what₂.Word → D.what₂.Word → ℝ}
    (hA : ∀ p, Agree δ M p) (H : SupportUnderDensityBound δ M X cN)
    (hC : ∀ u u' : D.what₂.Word, (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2] →
      Formalism.MainNotions.LocalBesselAndTopKernel.GLOB.CNT (X u u') (cN u u') ∧ PartnerSum (X u u'))
    (hfin : ∀ (T T' : ℕ) (w w' : Point D.host.E (D.R.rS + 1)),
      (Function.mulSupport fun p => KtopP M δ T T' p w w').Finite) :
    Formalism.MainNotions.LocalBesselAndTopKernel.GLOB.G2 δ M X cN := by
  intro u u' hT ϖ hϖ Dsup hD hdens ι _ w hw
  exact ⟨fun x y => hfin _ _ _ _, H hA u u' hT (hC u u' hT).1 (hC u u' hT).2 ϖ hϖ Dsup hD hdens ι w hw⟩
end Formalism.L2.SG.SupportG
