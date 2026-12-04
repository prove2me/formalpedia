-- Prove2me | Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:54:29.161034+00:00
-- url     : https://prove2.me/theorems/1da3bbaf-e9b6-5838-86f7-7494589a64ce
-- title:
--   Pull Eq Of Nat Trans
-- statement:
--   Definitions and structural lemmas for Pull Eq Of Nat Trans, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullEqOfNatTrans.lean

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
namespace GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
def cyl {G₁ G₂ : C' ⥤ C} (α : G₁ ⟶ G₂) : Fin 2 × C' ⥤ C := Functor.uncurry.obj (ComposableArrows.mk₁ α)
variable {n p : ℕ}
def chain {G₁ G₂ : C' ⥤ C} (α : G₁ ⟶ G₂) {a : Fin (p + 1) → Fin 2} {t : Fin (p + 1) → Fin (n + 1)}
    (ha : Monotone a) (ht : Monotone t) (s : ComposableArrows C' n) : ComposableArrows C p :=
  (ha.functor.prod' (ht.functor ⋙ s)) ⋙ cyl α
def up (s : ComposableArrows C' n) (b : Fin 2) (c : Fin (n + 1)) :
    (b, s.obj c) ⟶ (Fin.last 1, s.obj (Fin.last n)) :=
  (homOfLE (Fin.le_last b), s.map (homOfLE (Fin.le_last c)))
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
def val (s : ComposableArrows C' n) (f : CH.Cn F p) {a : Fin (p + 1) → Fin 2} {t : Fin (p + 1) → Fin (n + 1)}
    (ha : Monotone a) (ht : Monotone t) : F'.obj (s.obj (Fin.last n)) :=
  m₂.τ _ ((F.map ((cyl α).map (up s (a (Fin.last p)) (t (Fin.last p))))).hom (f (chain α ha ht s)))
section Combinatorics
def skip {m : ℕ} (i : Fin (m + 1)) (l : Fin m) : Fin (m + 2) := i.castSucc.succAbove (i.succAbove l)
end Combinatorics
section Prism
def pa {m : ℕ} (i : Fin (m + 1)) (t : Fin (m + 2)) : Fin 2 := if (i : ℕ) < t then Fin.last 1 else 0
theorem pa_mono {m : ℕ} (i : Fin (m + 1)) : Monotone (pa i) := by
  intro x y h
  have h' : (x : ℕ) ≤ y := h
  unfold pa
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Fin.zero_le _
  · exact le_rfl
theorem pt_mono {m : ℕ} (i : Fin (m + 1)) : Monotone i.predAbove := Fin.predAbove_right_monotone i
theorem sa_mono {m : ℕ} (k : Fin (m + 1)) : Monotone k.succAbove := (Fin.strictMono_succAbove k).monotone
end Prism
def htpy (n : ℕ) (f : CH.Cn F (n + 1)) : CH.Cn F' n := fun s =>
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • val m₂ α s f (pa_mono i) (pt_mono i)
def xv (s : ComposableArrows C' n) (f : CH.Cn F n) (i : Fin (n + 1)) (k : Fin (n + 2)) : F'.obj (s.obj (Fin.last n)) :=
  val m₂ α s f ((pa_mono i).comp (sa_mono k)) ((pt_mono i).comp (sa_mono k))
end GlobalTheory.CompanionTheory.CatPrism
end


