-- Prove2me | Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:41:18.51282+00:00
-- url     : https://prove2.me/theorems/3ee7a5a5-4c74-467a-b323-0e73cb9238dd
-- title:
--   Dz Gen Mat
-- statement:
--   Definitions and structural lemmas for Dz Gen Mat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenMat.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
namespace DiscreteGroups.sglob.DzType
section Ring
variable {R : Type} [CommRing R] {m : ℕ}
theorem wRev_sq : (1 : Matrix (Fin m) (Fin m) R).submatrix Fin.rev id * (1 : Matrix (Fin m) (Fin m) R).submatrix Fin.rev id
    = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Fin.rev i)]
  · simp [Matrix.one_apply]
  · intro l hl
    simp [Matrix.one_apply, Ne.symm hl]
def wRev (R : Type) [CommRing R] (m : ℕ) : GL (Fin m) R :=
  ⟨(1 : Matrix (Fin m) (Fin m) R).submatrix Fin.rev id, (1 : Matrix (Fin m) (Fin m) R).submatrix Fin.rev id,
    wRev_sq, wRev_sq⟩
end Ring
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
end Local
end DiscreteGroups.sglob.DzType


