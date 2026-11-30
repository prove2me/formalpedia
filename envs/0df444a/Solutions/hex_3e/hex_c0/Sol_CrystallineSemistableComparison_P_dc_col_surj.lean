-- Prove2me | solution 1 for CrystallineSemistableComparison.P.dc_col_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:24.426856+00:00
-- url     : https://prove2.me/submissions/cb553748-e9d5-4143-b5d9-99d321fd4c09

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_77.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexFlipIsomorphismStatement
import Definitions.hex_81.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullbackStatement
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Theorems.hex_e2.hex_5e.Thm_CrystallineSemistableComparison_Auxfb_zsm_cancel
import Theorems.hex_41.hex_4e.Thm_CrystallineSemistableComparison_Auxfb_stair_top
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {A : Cx.{w'} R} {K : DCx.{w} R} (e : DCx.AugCol A K) (s : R) (n : ℕ), (∀ p q, p + q + 1 = n → ExactUpTo s (K.dv p q) (K.dv p (q + 1))) → ExactUpTo s (e.η n) (K.dv n 0) → InjUpTo s (e.η (n + 1)) → SurjUpTo (s ^ (n + 2)) (e.edge.mapH n) := by
  intro R _ A K e s n hcol hη hinj c
  obtain ⟨x, hx, rfl⟩ := (P.cls_surj K.tot n).1 c
  have hD : K.D x.1 = 0 := congrArg Subtype.val hx
  obtain ⟨y, hy, hxy⟩ := Auxfb.stair_top K s n hcol x.1 x.2 (fun p q => by rw [hD]; rfl)
  set z := (s ^ n • x.1 - K.D y) n 0 with hz
  have hDz : K.D (K.sgl n 0 z) = 0 := by rw [← hxy, map_sub, K.DD, sub_zero, map_smul, hD, smul_zero]
  rw [K.D_sgl] at hDz
  have hv : K.dv n 0 z = 0 := by
    have h := congrFun (congrFun hDz n) 1
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      K.sgl_ne (K.dh n 0 z) (Or.inl (by omega) : n ≠ n + 1 ∨ 1 ≠ 0), K.sgl_self, zero_add] at h
    exact Auxfb.zsm_cancel n _ h
  have hh : K.dh n 0 z = 0 := by
    have h := congrFun (congrFun hDz (n + 1)) 0
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, K.sgl_self,
      K.sgl_ne (K.dv n 0 z) (Or.inl (by omega) : n + 1 ≠ n ∨ 0 ≠ 0 + 1), smul_zero, add_zero] at h
    exact h
  obtain ⟨a, ha⟩ := hη z hv
  have hda : s • A.d n a = 0 := hinj _ (by rw [← e.comm, ha, map_smul, hh, smul_zero])
  have hb : A.d n (s • a) = 0 := by rw [map_smul, hda]
  have hb' : K.tot.d n (e.edge.f n (s • a)) = 0 := by rw [e.edge.comm, hb, map_zero]
  refine ⟨A.cls (s • a) hb, ?_⟩
  rw [P.mapH_cls _ n _ hb hb', ← (P.cls_surj K.tot n).2.2.2.2 (s ^ (n + 2)) x hx (by rw [map_smul, hx, smul_zero]),
    (P.cls_surj K.tot n).2.2.1]
  have key : (e.edge.f n (s • a)).1 - s ^ (n + 2) • x.1 = K.D (-(s ^ 2 • y)) := by
    rw [show (e.edge.f n (s • a)).1 = K.sgl n 0 (e.η n (s • a)) from rfl, map_smul, ha, smul_smul, map_smul,
      ← hxy, map_neg, map_smul]
    module
  cases n with
  | zero =>
    have hy0 : y = 0 := funext fun p => funext fun q => hy p q (by omega)
    show _ ∈ (⊥ : Submodule R _)
    rw [Submodule.mem_bot]
    exact Subtype.ext (key.trans (by rw [hy0]; simp))
  | succ m =>
    have hyT : -(s ^ 2 • y) ∈ K.T m :=
      Submodule.neg_mem _ (Submodule.smul_mem _ _ fun p q h => hy p q (by omega))
    exact ⟨⟨_, hyT⟩, Subtype.ext key.symm⟩
end CrystallineSemistableComparison.P
