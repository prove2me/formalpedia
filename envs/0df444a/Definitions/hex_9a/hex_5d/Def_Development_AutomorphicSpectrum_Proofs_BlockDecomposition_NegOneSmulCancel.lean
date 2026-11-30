-- Prove2me | Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:52:15.42979+00:00
-- url     : https://prove2.me/theorems/9a5d6c13-3927-5135-bfd8-6f945a263243
-- title:
--   Neg One Smul Cancel
-- statement:
--   Definitions and structural lemmas for Neg One Smul Cancel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegOneSmulCancel.lean

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d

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
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.ConeZig
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (A : C ⥤ CommAlgCat.{0} R)
abbrev Ch (U : ObjectProperty C) (q : ℕ) : Type 1 := CH.Cn (CH.modF (U.ι ⋙ A)) q
def rM {U V : ObjectProperty C} (h : V ≤ U) :
    CH.Mor (CH.modF (U.ι ⋙ A)) (CH.modF (V.ι ⋙ A)) (RingHom.id R) where
  G := ObjectProperty.ιOfLE h
  τ _ := LinearMap.id
  nat _ _ := rfl
variable {A}
def Lm (a : IdF A) (U : ObjectProperty C) (q : ℕ) : Submodule R (Ch A U q) where
  carrier := {x | ∀ σ, x σ ∈ a.S _}
  add_mem' hx hy σ := (a.S _).add_mem (hx σ) (hy σ)
  zero_mem' σ := (a.S _).zero_mem
  smul_mem' r x hx σ := by
    change r • x σ ∈ a.S _
    exact Submodule.smul_of_tower_mem (a.S _) r (hx σ)
theorem Lm_d {a : IdF A} {U : ObjectProperty C} {q : ℕ} {x : Ch A U q} (hx : x ∈ Lm a U q) :
    CH.d _ q x ∈ Lm a U (q + 1) := by
  intro σ
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • _ ∈ a.S _
  refine (a.S _).sum_mem fun i _ => ?_
  exact Submodule.smul_of_tower_mem (a.S _) _ (a.map_mem _ (hx _))
theorem Lm_res {a : IdF A} {U V : ObjectProperty C} (h : V ≤ U) {q : ℕ} {x : Ch A U q} (hx : x ∈ Lm a U q) :
    resB A h x ∈ Lm a V q := fun σ => hx (σ ⋙ ObjectProperty.ιOfLE h)
theorem Lm_le {a b : IdF A} (hab : ∀ T, a.S T ≤ b.S T) {U : ObjectProperty C} {q : ℕ} {x : Ch A U q}
    (hx : x ∈ Lm a U q) : x ∈ Lm b U q := fun σ => hab _ (hx σ)
variable {N : ℕ} (W : Fin N → ObjectProperty C)
def fc {p : ℕ} (k : Fin (p + 2)) (i : Idx (p + 2) N) : Idx (p + 1) N :=
  ⟨i.1 ∘ k.succAbove, i.2.comp (Fin.strictMono_succAbove k)⟩
theorem cap_le {p : ℕ} (k : Fin (p + 2)) (i : Idx (p + 2) N) : capT W i.1 ≤ capT W (fc k i).1 :=
  fun _ h _ => h _
theorem x_congr {ι : Type} {f : ι → ObjectProperty C} {V : ObjectProperty C} {q : ℕ} (x : ∀ i, Ch A (f i) q)
    {i i' : ι} (e : i = i') (h : V ≤ f i) (h' : V ≤ f i') : resB A h (x i) = resB A h' (x i') := by
  subst e; rfl
variable (A)
def cosK : CosCx.{1} R where
  K p :=
    { X := fun q => ∀ i : Idx (p + 1) N, Ch A (capT W i.1) q
      d := fun q => LinearMap.pi fun i => (CH.d _ q).comp (LinearMap.proj i)
      dd := fun q x => funext fun i => CH.d_d _ q (x i) }
  δ p k := ⟨fun q => LinearMap.pi fun i => ((rM A (cap_le W k i)).pullC q).comp (LinearMap.proj (fc k i)),
    fun q x => funext fun i => (rM A (cap_le W k i)).d_pullC q (x (fc k i))⟩
  rel p j t q x := by
    funext i
    have e : fc (t.predAbove j) (fc (j.succAbove t) i) = fc t (fc j i) :=
      Subtype.ext (funext fun k => congrArg i.1 (Fin.succAbove_succAbove_succAbove_predAbove j t k))
    exact x_congr (f := fun i : Idx (p + 1) N => capT W i.1) x e (fun _ h _ => h _) (fun _ h _ => h _)
abbrev KK : DCx.{1} R := (cosK A W).dcx
variable {A W}
theorem dh_apply {p q : ℕ} (x : (KK A W).X p q) (i : Idx (p + 2) N) :
    (KK A W).dh p q x i = ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • resB A (cap_le W k i) (x (fc k i)) := by
  refine (congrFun (Cos.d_apply ((cosK A W).cos q) p x) i).trans ?_
  rw [Finset.sum_apply]
  rfl
def dfil (Fil : ℤ → IdF A) (hanti : ∀ {r r' : ℤ}, r ≤ r' → ∀ T, (Fil r').S T ≤ (Fil r).S T) :
    GlobalTheory.CompanionTheory.ConeCech.DFil (KK A W) where
  L r p q := Submodule.pi Set.univ fun i : Idx (p + 1) N => Lm (Fil r) (capT W i.1) q
  mem_h r p q x hx i _ := by
    rw [dh_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Submodule.smul_of_tower_mem _ _ (Lm_res _ (hx _ trivial))
  mem_v r p q x hx i _ := Lm_d (hx i trivial)
  anti h p q x hx i _ := Lm_le (hanti h) (hx i trivial)
end GlobalTheory.CompanionTheory.ConeZig
namespace GlobalTheory.CompanionTheory.ConeZig
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
def bm {U V : ObjectProperty C} (h : V ≤ U) (l : Ch A V 1) (q : ℕ) : Ch A U q →ₗ[R] Ch A V (q + 1) :=
  ((CH.mulP (V.ι ⋙ A)).cupC (rfl : q + 1 = q + 1)).flip l ∘ₗ (rM A h).pullC q
variable {N : ℕ} {W : Fin N → ObjectProperty C} (b : ∀ α, Ch A (W α) 1)
theorem capT_at {m : ℕ} (i : Idx m N) (a : Fin m) : capT W i.1 ≤ W (i.1 a) := fun _ h => h a
def LL {m : ℕ} (i : Idx m N) (a c : Fin m) : Ch A (capT W i.1) 1 :=
  resB A (capT_at i a) (b (i.1 a)) - resB A (capT_at i c) (b (i.1 c))
def BB (p q : ℕ) : (KK A W).X p q →ₗ[R] (KK A W).X (p + 1) (q + 1) :=
  LinearMap.pi fun i : Idx (p + 2) N => bm (cap_le W (Fin.last (p + 1)) i)
    (LL b i (Fin.last p).castSucc (Fin.last (p + 1))) q ∘ₗ LinearMap.proj (fc (Fin.last (p + 1)) i)
variable {V : ObjectProperty C} (hWV : ∀ α, W α ≤ V) (z : Ch A V 2)
theorem capV (hW : ∀ α, W α ≤ V) {p : ℕ} (i : Idx (p + 1) N) : capT W i.1 ≤ V := (capT_at i 0).trans (hW _)
def aa (k : ℕ) : (KK A W).X 0 (2 * k) := fun i => resB A (capV hWV i) (cupPowC (V.ι ⋙ A) z k)
def gg (k : ℕ) : (KK A W).X 0 (2 * k + 1) := fun i =>
  (CH.mulP _).cupC rfl (resB A (capV hWV i) (cupPowC (V.ι ⋙ A) z k)) (resB A (capT_at i 0) (b (i.1 0)))
def PP (k : ℕ) : (KK A W).X k k :=
  Nat.rec (motive := fun k => (KK A W).X k k) (aa hWV z 0) (fun k y => (-1 : ℤ) ^ k • BB b k k y) k
end GlobalTheory.CompanionTheory.ConeZig


