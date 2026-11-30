-- Prove2me | Definitions.hex_c1.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_CechLevel
-- name    : Development_EtaleCohomology_EtaleSheaves_CechLevel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:58.844099+00:00
-- url     : https://prove2.me/theorems/c1a53801-b311-4331-9525-2c2a44357be5
-- title:
--   Cech Level
-- statement:
--   Definitions and structural lemmas for Cech Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevel.lean

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut CochainComplex CochainComplex.HomComplex
namespace LateralTheory.E.SSPf
def kbc {Y X S S₀ : Scheme.{0}} (k : Y ⟶ X) (t : X ⟶ S) (c : S₀ ⟶ S) : pullback (k ≫ t) c ⟶ pullback t c :=
  pullback.map (k ≫ t) c t c k (𝟙 _) (𝟙 _) (by simp) (by simp)
theorem kbc_fst {Y X S S₀ : Scheme.{0}} (k : Y ⟶ X) (t : X ⟶ S) (c : S₀ ⟶ S) :
    pullback.fst (k ≫ t) c ≫ k = kbc k t c ≫ pullback.fst t c := by
  unfold kbc pullback.map
  rw [pullback.lift_fst]
def cechBC {Y X S S₀ : Scheme.{0}} (k : Y ⟶ X) (t : X ⟶ S) (c : S₀ ⟶ S) : cech (kbc k t c) ⟶ cech k :=
  Arrow.mapCechNerve (Arrow.homMk (f := Arrow.mk (yoneda.map (kbc k t c))) (g := Arrow.mk (yoneda.map k))
    (yoneda.map (pullback.fst (k ≫ t) c)) (yoneda.map (pullback.fst t c))
    (by simp only [Arrow.mk_hom, ← Functor.map_comp, kbc_fst]))
def CechCmp : Prop := Hyp → ∀ (q : ℕ) (i : ℤ) {Y X S S₀ : Scheme.{0}} (k : Y ⟶ X) (t : X ⟶ S) (c : S₀ ⟶ S),
  IsIntegralHom k → Surjective k → IsUnit (q : Γ(S, ⊤)) → ∀ n : ℤ,
  Subsingleton (Hrel _ (cechBC k t c) (tw q i) n) → Subsingleton (Hrel _ (sch.map (pullback.fst t c)) (tw q i) n)
def CechFilt : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) {E₀ E : Spc} (g : E₀ ⟶ E) (n : ℤ),
  (∀ p : ℕ, Subsingleton (Hrel R (disc.map (g.app (op (SimplexCategory.mk p)))) F (n - p))) → Subsingleton (Hrel R g F n)
def CechLevel : Prop := ∀ {Y X S S₀ : Scheme.{0}} (k : Y ⟶ X) (t : X ⟶ S) (c : S₀ ⟶ S), IsIntegralHom k →
  ∀ (p : ℕ) (R : Type) [CommRing R] (F : Shv R) (m : ℤ),
  (p = 0 → Subsingleton (Hrel R (sch.map (pullback.fst (k ≫ t) c)) F m)) →
  (0 < p → ∀ (W : Scheme.{0}) (w : W ⟶ X), IsIntegralHom w → Subsingleton (Hrel R (sch.map (pullback.fst (w ≫ t) c)) F m)) →
  Subsingleton (Hrel R (disc.map ((cechBC k t c).app (op (SimplexCategory.mk p)))) F m)
def SS : Prop := Hyp → ∀ (q : ℕ) (i : ℤ) {Y X S S₀ : Scheme.{0}} (k : Y ⟶ X) (t : X ⟶ S) (c : S₀ ⟶ S),
  IsIntegralHom k → Surjective k → IsUnit (q : Γ(S, ⊤)) → ∀ n : ℤ,
  (∀ m, Subsingleton (Hrel _ (sch.map (pullback.fst (k ≫ t) c)) (tw q i) m)) →
  (∀ (W : Scheme.{0}) (w : W ⟶ X), IsIntegralHom w → ∀ m < n,
    Subsingleton (Hrel _ (sch.map (pullback.fst (w ≫ t) c)) (tw q i) m)) →
  Subsingleton (Hrel _ (sch.map (pullback.fst t c)) (tw q i) n)
end LateralTheory.E.SSPf


