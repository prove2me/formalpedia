-- Prove2me | Definitions.hex_b5.hex_d0.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_BoundB
-- name    : CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_BoundB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:00:53.547154+00:00
-- url     : https://prove2.me/theorems/b5d0c342-3a3c-519d-91e0-7eaba04336a2
-- title:
--   Bound B
-- statement:
--   Definitions and structural lemmas for Bound B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/BoundB.lean

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfFixedMemSpanTranslates
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Mathlib
import Definitions.hex_3b.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvectorLiftOfSurjectionStatement
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel Matrix
namespace CompanionTheory.RgGu.NR.BoundB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def zd (d : ℕ) (t : kˣ) (i : Fin (d + d)) : kˣ := if blk (blk2 d) i = 0 then t else 1
def Zt (d : ℕ) (t : kˣ) : GL (Fin (d + d)) k := diagT k (Fin (d + d)) (zd d t)
theorem Zt_val (d : ℕ) (t : kˣ) : ((Zt d t : GL (Fin (d + d)) k) : Matrix (Fin (d + d)) (Fin (d + d)) k) =
    diagonal fun i => ((zd d t i : kˣ) : k) := by
  rw [Zt, val_diagT]
theorem Zt_mem (d : ℕ) (t : kˣ) : Zt d t ∈ parab k (blk2 d) := by
  show ((Zt d t : GL (Fin (d + d)) k) : Matrix (Fin (d + d)) (Fin (d + d)) k).BlockTriangular (blk (blk2 d))
  intro i j hij
  rw [Zt_val, diagonal_apply_ne]
  rintro rfl
  exact lt_irrefl _ hij
section Rep
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
def avL (π : Representation ℂ G V) (K : Subgroup G) (H : Subgroup K) [Fintype (K ⧸ H)] : Module.End ℂ V :=
  ∑ q : K ⧸ H, π ((q.out : K) : G)
end Rep
section Gen
variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
end Gen
end CompanionTheory.RgGu.NR.BoundB
namespace CompanionTheory.RgGu.NR
end CompanionTheory.RgGu.NR


