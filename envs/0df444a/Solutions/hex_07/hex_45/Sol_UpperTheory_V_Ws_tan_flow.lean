-- Prove2me | solution 1 for UpperTheory.V.Ws.tan_flow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:21.953913+00:00
-- url     : https://prove2.me/submissions/e42a29ac-5212-456e-8ca7-8b528d898ac0

import Definitions.hex_40.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanDefs
import Definitions.hex_97.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanFlow
import Theorems.hex_fd.hex_f3.Thm_UpperTheory_V_Ws_rank_le_of_lowest
import Theorems.hex_c7.hex_5a.Thm_UpperTheory_V_Ws_tan_lowest
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_d3.hex_84.Thm_UpperTheory_V_Ws_Fr_cmpT_fst
import Theorems.hex_92.hex_7f.Thm_UpperTheory_V_Ws_Fr_cmpT_snd
import Theorems.hex_96.hex_63.Thm_UpperTheory_V_Ws_cmp_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] (Φ : Fr O Γ) {k : Type} [Field k]
    (S : Finset (ℤ × ℤ)) (c c₀ : PD Φ.ι Γ k) (m : Fin 4 → ℤ) (hm : Symp m)
    (hr : ∀ g, Lim m (c.r g) (c₀.r g)) (hn : ∀ v, Lim m (c.n v) (c₀.n v)) :
    Module.rank k (Φ.TanS S c) ≤ Module.rank k (Φ.TanS S c₀) := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ i j, |m i - m j| < N :=
    ⟨∑ z : Fin 4 × Fin 4, |m z.1 - m z.2| + 1, fun i j => Int.lt_add_one_of_le
      (Finset.single_le_sum (f := fun z : Fin 4 × Fin 4 => |m z.1 - m z.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j)))⟩
  have ge : ∀ {p : ℤ} {Z : M4 k}, (∀ q < p, cmp m q Z = 0) → FGe m p Z := by
    intro p Z h i j hij
    have := congrFun (congrFun (h _ hij) i) j
    simpa [cmp_apply] using this
  have cc : ∀ (p q : ℤ) (Z : M4 k), cmp m p (cmp m q Z) = if p = q then cmp m q Z else 0 := by
    intro p q Z
    ext i j
    by_cases h : p = q
    · subst h; simp only [cmp_apply, if_true]; split_ifs <;> rfl
    · simp only [cmp_apply, if_neg h, Matrix.zero_apply]
      split_ifs with h1 h2
      · omega
      all_goals rfl
  refine rank_le_of_lowest (Φ.cmpT m) _ _ (fun p q x => ?_) ⟨-N, fun q hq => ?_⟩ ⟨N, fun x hx => ?_⟩ fun p x hx h => ?_
  · refine Prod.ext (funext fun g => ?_) (funext fun v => ?_)
    · rw [Fr.cmpT_fst, Fr.cmpT_fst, cc]; split_ifs <;> rfl
    · rw [Fr.cmpT_snd, Fr.cmpT_snd, cc]; split_ifs <;> rfl
  · have : ∀ Z : M4 k, cmp m q Z = 0 := fun Z => by
      ext i j
      have := abs_lt.1 (hN i j)
      rw [cmp_apply, if_neg (by omega)]; rfl
    exact LinearMap.ext fun x => Prod.ext (funext fun g => this _) (funext fun v => this _)
  · refine Prod.ext (funext fun g => ?_) (funext fun v => ?_) <;> ext i j
    · exact ge (fun q hq => congrArg (·.1 g) (hx q hq)) i j (abs_lt.1 (hN i j)).2
    · exact ge (fun q hq => congrArg (·.2 v) (hx q hq)) i j (abs_lt.1 (hN i j)).2
  · exact tan_lowest Φ S c c₀ m hm hr hn p x hx (fun g => ge fun q hq => congrArg (·.1 g) (h q hq))
      fun v => ge fun q hq => congrArg (·.2 v) (h q hq)
end UpperTheory.V.Ws
