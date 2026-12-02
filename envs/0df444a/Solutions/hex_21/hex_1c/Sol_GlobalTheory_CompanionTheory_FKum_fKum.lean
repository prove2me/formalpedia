-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FKum.fKum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:25:33.380605+00:00
-- url     : https://prove2.me/submissions/e749f03b-42b9-46ff-bfef-ec6b1e0655c8

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
import Theorems.hex_ab.hex_d4.Thm_GlobalTheory_CompanionTheory_FKum_exists_root
import Theorems.hex_16.hex_44.Thm_GlobalTheory_CompanionTheory_FKum_hr_eq
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_CompanionTheory_FKum_chain_val
import Theorems.hex_0e.hex_1b.Thm_GlobalTheory_CompanionTheory_FKum_chain_pow
import Theorems.hex_59.hex_1b.Thm_GlobalTheory_CompanionTheory_FKum_pow_field
import Theorems.hex_42.hex_1c.Thm_GlobalTheory_CompanionTheory_FKum_kum_of
import Theorems.hex_b0.hex_40.Thm_GlobalTheory_CompanionTheory_FKum_log_of
import Theorems.hex_5d.hex_99.Thm_GlobalTheory_CompanionTheory_FKum_r_eq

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
namespace GlobalTheory.CompanionTheory.FKum
theorem _root_.solution (hR : RootPow) (hL : LcLog) : FKum := by
  intro hN l _ H r K M D D' π hBC C _ G Λ n
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hb : ∀ c, ∃ b : SU (Ao G c) ⟶ D'.Y, b ≫ π = gU (Ao G c) ≫ Λ.p c ∧
      b ≫ D'.f = geomPt M (Ao G c) (G.obj c).2 := fun c =>
    hBC.2.1 _ _ _ (by rw [Category.assoc, Λ.hp, geomPt_fst])
  choose p' hπ hf using hb
  have hω : ∀ (c c' : C) (φ : c ⟶ c'), ∃ ω : ((Ao G c').A)ˣ, ω ^ l ^ n = Λ.w φ := fun c c' φ => exists_root _ n _
  choose ω hω using hω
  have hfh : ∀ {c c' : C} (φ : c ⟶ c'), (sg G φ ≫ p' c) ≫ D'.f = p' c' ≫ D'.f := by
    intro c c' φ
    rw [Category.assoc, hf, hf]
    exact (pts H r M G n).nat φ
  have hr : ∀ {c c' : C} (φ : c ⟶ c'), tuU (Ao G c') (ω c c' φ) ^ l ^ n = D'.u (sg G φ ≫ p' c) (p' c') (hfh φ) := by
    intro c c' φ
    rw [← map_pow, hω c c' φ]
    exact Units.ext (hr_eq hBC Λ p' hπ φ _)
  have hz : ∀ s : ComposableArrows C 2, ∃ f : LocallyConstant (SU (Ao G (s.obj (Fin.last 2)))) (ZMod (l ^ n)),
      IsPow (r.zeta (Ao G (s.obj (Fin.last 2))) n) f
        (tu (Ao G (s.obj (Fin.last 2))) (chU G (s.map' 1 2) (ω _ _ (s.map' 0 1)) (ω _ _ (s.map' 1 2)) (ω _ _ (s.map' 0 2))).val) := by
    intro s
    refine (hR (l ^ n) _ _).1 _ ?_
    have h := chain_pow p' (s.map' 0 1) (s.map' 1 2) (s.map' 0 2) (by rw [← s.map_comp]; rfl) (l ^ n)
      (tuU _ (ω _ _ (s.map' 0 1))) (tuU _ (ω _ _ (s.map' 1 2))) (tuU _ (ω _ _ (s.map' 0 2)))
      (hfh _) (hfh _) (hfh _) (hr _) (hr _) (hr _)
    rw [chain_val] at h
    exact congrArg Units.val h
  choose z hz using hz
  refine ⟨z, kum_of H r G n z p' hf ω hfh hr fun s => pow_field H r G n _ _ _ (hz s), log_of hN H r G n Λ z fun s => ?_⟩
  have h := hL l H r (Ao G (s.obj (Fin.last 2))) (G.obj (s.obj (Fin.last 2))).1.property n _ (z s) (hz s)
  rw [← Units.val_pow_eq_pow_val, ← r_eq Λ n ω hω s] at h
  exact h
end GlobalTheory.CompanionTheory.FKum
