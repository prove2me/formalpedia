-- Prove2me | Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:55:22.016817+00:00
-- url     : https://prove2.me/theorems/ba0cf892-b250-5f99-a527-d5deff232b12
-- title:
--   Hk Iter Cont On
-- statement:
--   Definitions and structural lemmas for Hk Iter Cont On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/HkIterContOn.lean

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
section Mean
variable {G : Type} [Group G]
def mn (S : Subgroup G) {E : Type} [AddCommGroup E] [Module ℝ E]
    (e : Quotient (QuotientGroup.rightRel S) → E) : E :=
  ((S.index : ℝ))⁻¹ • ∑ᶠ c, e c
end Mean
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
def pb {q : ℕ} (g : Gp L N) (ω : Form (HS L N) q) : Form (HS L N) q :=
  fun h => (ω (actL g h)).compContinuousLinearMap (actL g)
abbrev Sg (q : GK L N) : Subgroup (Gm L N) :=
  ((toK L N).range.map (MulAut.conj q⁻¹).toMonoidHom).comap (toK L N)
def Hk {k : ℕ} (q : GK L N) (ω : Form (HS L N) k) : Form (HS L N) k :=
  fun h => mn (Sg q) fun c => pb (toP L N (q * toK L N (Quotient.out c))) ω h
end PositivityTheory.KB.JoinReconstruction
end


