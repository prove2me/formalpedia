-- Prove2me | solution 1 for GlobalTheory.HeightCounting.ReadingModel.chiTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:57:34.755997+00:00
-- url     : https://prove2.me/submissions/1dc14738-51f5-48eb-8ca1-b32d62fd7a4a

import Mathlib
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.ReadingModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain
variable {D : D7} {cf : CharFrame D} {b0 b1 : Big D} {Sx : Finset (PlE D.host)} {T : TwR D.LL0 D.nd}
variable (hE : IsEmpty D.nd.Loc) (F : TwF T) (S : RingSpec D cf b0 b1 Sx T)
  (ex : NExp D.R D.host D.what₂ D.LL0 D.nd (T.ntw hE F (TwL.empty T)))
  (h0 : ∀ g : G0g D.nd, D.what₂.embLL ((ex.eLL0 g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (th : NTh D.R D.host D.what₂ D.LL0 D.nd (T.ntw hE F (TwL.empty T)) ex)
namespace GlobalTheory.HeightCounting.ReadingModel
theorem _root_.solution : NormalizedCharacterCompatibility (withRings hE F S ex h0 th) (chiData hE F S ex h0 th) :=
  ⟨fun a => hE.elim a, S.del_fix, S.delta, S.chi1, S.ringSpec_sidedEmbedding_fixedField, S.etaT_unr, S.etaT_inf, fun _ a => PEmpty.elim a⟩
end GlobalTheory.HeightCounting.ReadingModel
