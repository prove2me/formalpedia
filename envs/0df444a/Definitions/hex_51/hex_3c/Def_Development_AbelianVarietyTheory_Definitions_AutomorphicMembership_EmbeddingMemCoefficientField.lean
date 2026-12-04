-- Prove2me | Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:08.798416+00:00
-- url     : https://prove2.me/theorems/513c9b93-850f-529c-bfc1-a494170974e8
-- title:
--   Embedding Mem Coefficient Field
-- statement:
--   Definitions and structural lemmas for Embedding Mem Coefficient Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingMemCoefficientField.lean

import Mathlib
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeightCounting.ReadingModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain
def ofFrame {D : D7} (F : TwFrame D) : TwFrameC D :=
  ⟨F.K0, F.eO0, F.j0, F.Lw, F.eO, F.eOk, F.iCq, F.S0x⟩
def toFrame {D : D7} (F : TwFrameC D) : TwFrame D :=
  ⟨F.K0, F.eO0, F.j0, F.Lw, F.eO, F.eOk, F.iCq, F.S0x⟩
section
variable {D : D7} {cf : CharFrame D} {b0 b1 : Big D} {Sx : Finset (PlE D.host)} {T : TwR D.LL0 D.nd}
variable (hE : IsEmpty D.nd.Loc) (F : TwF T) (S : RingSpec D cf b0 b1 Sx T)
  (ex : NExp D.R D.host D.what₂ D.LL0 D.nd (T.ntw hE F (TwL.empty T)))
  (h0 : ∀ g : G0g D.nd, D.what₂.embLL ((ex.eLL0 g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (th : NTh D.R D.host D.what₂ D.LL0 D.nd (T.ntw hE F (TwL.empty T)) ex)
def withRings : D7 := setTw D (T.ntw hE F (TwL.empty T)) ex h0 th S.br S.br_ind
def chiData : NChiData (withRings hE F S ex h0 th) :=
  ⟨S.mu0H, S.etaH, S.delH, fun a => hE.elim a, fun _ a => PEmpty.elim a, S.embO⟩
def charFrame : CharFrame (withRings hE F S ex h0 th) :=
  ⟨cf.P, cf.W, cf.mu0, cf.eta, cf.chiPsi, cf.del, cf.del', cf.isMu0, cf.isEta, cf.isChi, cf.isDel, cf.isDel'⟩
def frameC : TwFrameC (withRings hE F S ex h0 th) :=
  ⟨S.K0, S.eO0, S.j0, S.Lw, S.eO, S.eOk, S.iCq, fun _ => Sx⟩
end
end GlobalTheory.HeightCounting.ReadingModel
end


