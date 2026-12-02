-- Prove2me | Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBounds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBounds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:03.218158+00:00
-- url     : https://prove2.me/theorems/3f4c322c-d3ca-5b28-b37c-ac2d66952f67
-- title:
--   Twisted Orbit Norm Bounds
-- statement:
--   Definitions and structural lemmas for Twisted Orbit Norm Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitNormBounds.lean

import Mathlib
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_c7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConj
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.AtPBd
variable {p : ℕ} [Fact p.Prime]
def EBd {n : ℕ} (M : Matrix (Fin n) (Fin n) (PadicAlgCl p)) (c : ℝ) : Prop :=
  GlobalTheory.InnerAutomorphism.EntriesBounded M c
end GlobalTheory.AtPBd
noncomputable section
namespace GlobalTheory.AtPBd
variable {p : ℕ} [Fact p.Prime]
def GB (G : HTGroup p) (r : ℕ) (g : Gr G r) (c : ℝ) : Prop :=
  EBd ((g.1 : Matrix (Fin 1) (Fin 1) (Qr p r)).map (Qr p r).val) c ∧
    ∀ w, EBd ((g.2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) r)).map (GlobalTheory.LKRes.Model.mulMap p (G.Fw w) r)) c
variable (G : HTGroup p) (r : ℕ)
end GlobalTheory.AtPBd
noncomputable section
namespace GlobalTheory.AtPBd
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p) (r : ℕ)
end GlobalTheory.AtPBd
noncomputable section
namespace GlobalTheory.AtPBd
section Iter
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p) (r : ℕ)
end Iter
end GlobalTheory.AtPBd


