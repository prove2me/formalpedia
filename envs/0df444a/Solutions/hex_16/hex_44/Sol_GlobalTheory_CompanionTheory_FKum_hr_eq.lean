-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FKum.hr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:08:35.175646+00:00
-- url     : https://prove2.me/submissions/a9ca3e30-bdce-4eef-97ae-e1a6322f5a90

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
import Theorems.hex_2b.hex_ea.Thm_GlobalTheory_CompanionTheory_FKum_u_congr
import Theorems.hex_c3.hex_d7.Thm_GlobalTheory_CompanionTheory_FKum_tu_of_sharp
import Theorems.hex_e9.hex_d0.Thm_GlobalTheory_CompanionTheory_FKum_sg_gU
import Theorems.hex_67.hex_de.Thm_GlobalTheory_CompanionTheory_FKum_sgU_pt
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : Model l K} {C : Type 1} [Category.{0} C]
variable {D : LineData M.X} {D' : LineData (gb M)} {π : D'.Y ⟶ D.Y} {G : C ⥤ El M.P}
namespace GlobalTheory.CompanionTheory.FKum
theorem _root_.solution (hBC : D.IsBC (pullback.fst _ _ ≫ pullback.fst _ _ : gb M ⟶ M.X) D' π) (Λ : Lift G D)
    (p' : ∀ c, SU (Ao G c) ⟶ D'.Y) (hπ : ∀ c, p' c ≫ π = gU (Ao G c) ≫ Λ.p c) {c c' : C} (φ : c ⟶ c')
    (h : (sg G φ ≫ p' c) ≫ D'.f = p' c' ≫ D'.f) :
    tu (Ao G c') (Λ.w φ).val = (D'.u (sg G φ ≫ p' c) (p' c') h).val := by
  have h0 : (sgU G φ ≫ Λ.p c) ≫ D.f = Λ.p c' ≫ D.f := by
    rw [Category.assoc, Λ.hp, Λ.hp, sgU_pt]
  have h1 : (gU (Ao G c') ≫ sgU G φ ≫ Λ.p c) ≫ D.f = (gU (Ao G c') ≫ Λ.p c') ≫ D.f := by
    rw [Category.assoc, Category.assoc, ← Category.assoc (sgU G φ), h0, Category.assoc]
  have h2 : ((sg G φ ≫ p' c) ≫ π) ≫ D.f = (p' c' ≫ π) ≫ D.f := by
    have key : ∀ {V : Scheme.{0}} (t : V ⟶ D'.Y), (t ≫ π) ≫ D.f =
        (t ≫ D'.f) ≫ (pullback.fst _ _ ≫ pullback.fst _ _ : gb M ⟶ M.X) := fun t => by
      rw [Category.assoc, hBC.1, Category.assoc]
    rw [key, key, h]
  rw [tu_of_sharp D _ _ _ h0 _ (Λ.hw φ h0) h1, hBC.2.2 _ _ _ h h2]
  refine congrArg Units.val (u_congr D ?_ (hπ c').symm _ _)
  rw [Category.assoc, hπ, ← Category.assoc, ← sg_gU, Category.assoc]
end GlobalTheory.CompanionTheory.FKum
