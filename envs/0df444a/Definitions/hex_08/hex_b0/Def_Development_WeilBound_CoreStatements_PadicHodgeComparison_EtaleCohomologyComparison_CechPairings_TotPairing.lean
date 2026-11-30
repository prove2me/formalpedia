-- Prove2me | Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:24:11.093219+00:00
-- url     : https://prove2.me/theorems/08b0dd5a-7931-5a4d-9114-5d89c9f9c8bb
-- title:
--   Tot Pairing
-- statement:
--   Definitions and structural lemmas for Tot Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/TotPairing.lean

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Theorems.hex_8b.hex_8a.Thm_GlobalTheory_CatH_DSq_term_congr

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
namespace CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
theorem term_comp {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {p m n : ℕ}
    (s : ComposableArrows C n) (f : Cn F p)
    (g : Fin (m + 1) → Fin (n + 1)) (hg : Monotone g) (k : Fin (p + 1) → Fin (m + 1)) (hk : Monotone k) :
    (F.map (s.map (homOfLE (Fin.le_last (g (Fin.last m)))))).hom (term F (hg.functor ⋙ s) f k hk) =
      term F s f (g ∘ k) (hg.comp hk) := by
  have e : (hg.functor ⋙ s).map (homOfLE (Fin.le_last (k (Fin.last p)))) ≫ s.map (homOfLE (Fin.le_last (g (Fin.last m)))) =
      s.map (homOfLE (Fin.le_last (g (k (Fin.last p))))) := by
    change s.map _ ≫ s.map _ = _
    rw [← s.map_comp]; rfl
  show (F.map ((hg.functor ⋙ s).map (homOfLE (Fin.le_last (k (Fin.last p))))) ≫
    F.map (s.map (homOfLE (Fin.le_last (g (Fin.last m)))))).hom (f ((hg.comp hk).functor ⋙ s)) = _
  rw [← F.map_comp, e]
  rfl
theorem term_d {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {p n : ℕ}
    (s : ComposableArrows C n) (f : Cn F p)
    (g : Fin (p + 2) → Fin (n + 1)) (hg : Monotone g) :
    term F s (d F p f) g hg = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      term F s f (g ∘ i.succAbove) (hg.comp (Fin.strictMono_succAbove i).monotone) := by
  have e : d F p f (hg.functor ⋙ s) = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      term F (hg.functor ⋙ s) f i.succAbove (Fin.strictMono_succAbove i).monotone := rfl
  show (F.map (s.map (homOfLE (Fin.le_last (g (Fin.last (p + 1))))))).hom (d F p f (hg.functor ⋙ s)) = _
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, term_comp]
theorem cupC_apply {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ : C ⥤ ModuleCat.{w} R}
    {F₂ : C ⥤ ModuleCat.{w'} R} {F₃ : C ⥤ ModuleCat.{w''} R} (P : Pairing F₁ F₂ F₃) {p q n : ℕ} (h : p + q = n)
    (f : Cn F₁ p) (g : Cn F₂ q) (s : ComposableArrows C n) :
    P.cupC h f g s = P.μ _ (term F₁ s f (front h) (front_mono h)) (term F₂ s g (back h) (back_mono h)) := rfl
theorem sum_split {M : Type*} [AddCommMonoid M] {N a b : ℕ} (e : N = a + b) (φ : Fin N → M) :
    ∑ i, φ i = ∑ j : Fin a, φ (Fin.cast e.symm (Fin.castAdd b j)) + ∑ k : Fin b, φ (Fin.cast e.symm (Fin.natAdd a k)) := by
  subst e; simp [Fin.sum_univ_add]
theorem sa_val {N : ℕ} (i : Fin (N + 1)) (t : Fin N) : (i.succAbove t : ℕ) = if (t : ℕ) < i then (t : ℕ) else t + 1 := by
  rcases lt_or_ge (t : ℕ) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]; simp; omega
theorem four {M : Type*} [AddCommGroup M] {x y A B a b : M} (h1 : x = A) (h2 : y = B) (h3 : a + b = 0) :
    x + y = (A + a) + (b + B) := by
  subst h1 h2; rw [eq_neg_of_add_eq_zero_left h3]; abel
end CrystallineSemistableComparison.Auxff
theorem CrystallineSemistableComparison.P.leibniz : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ : C ⥤ ModuleCat.{w} R} {F₂ : C ⥤ ModuleCat.{w'} R} {F₃ : C ⥤ ModuleCat.{w''} R} (P : Pairing F₁ F₂ F₃) {p q n : ℕ} (h : p + q = n) (f : Cn F₁ p) (g : Cn F₂ q), d F₃ n (P.cupC h f g) = P.cupC (p := p + 1) (q := q) (by omega) (d F₁ p f) g + (-1 : ℤ) ^ p • P.cupC (p := p) (q := q + 1) (by omega) f (d F₂ q g) := by
  intro R _ C _ F₁ F₂ F₃ P p q n h f g
  subst h
  funext s
  have hL : d F₃ (p + q) (P.cupC rfl f g) s = ∑ i : Fin (p + q + 2), (-1 : ℤ) ^ (i : ℕ) •
      P.μ _ (term F₁ s f (i.succAbove ∘ front (rfl : p + q = p + q)) ((Fin.strictMono_succAbove i).monotone.comp (front_mono _)))
        (term F₂ s g (i.succAbove ∘ back (rfl : p + q = p + q)) ((Fin.strictMono_succAbove i).monotone.comp (back_mono _))) := by
    show ∑ i : Fin (p + q + 2), (-1 : ℤ) ^ (i : ℕ) • (F₃.map (GlobalTheory.CatH.toLast i s)).hom (P.cupC rfl f g (GlobalTheory.CatH.face i s)) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CrystallineSemistableComparison.Auxff.cupC_apply, ← P.nat, term_face, term_face]
  rw [hL, Pi.add_apply, Pi.smul_apply, CrystallineSemistableComparison.Auxff.cupC_apply, CrystallineSemistableComparison.Auxff.cupC_apply, CrystallineSemistableComparison.Auxff.term_d, CrystallineSemistableComparison.Auxff.term_d]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [CrystallineSemistableComparison.Auxff.sum_split (show p + q + 2 = (p + 1) + (q + 1) by omega), Fin.sum_univ_castSucc (n := p + 1),
    Fin.sum_univ_succ (n := q + 1), smul_add, Finset.smul_sum]
  refine CrystallineSemistableComparison.Auxff.four (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun k _ => ?_) ?_
  · congr 1
    refine congrArg₂ (fun x y => P.μ _ x y) (term_congr _ _ _ _ _ ?_) (term_congr _ _ _ _ _ ?_) <;>
        funext t <;> apply Fin.ext <;> simp only [Function.comp, CrystallineSemistableComparison.Auxff.sa_val, front, back, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd, Fin.val_succ, Fin.val_last, Fin.val_zero] <;> split_ifs <;> omega
  · rw [smul_smul, ← pow_add]
    congr 1
    · congr 1; simp; omega
    · refine congrArg₂ (fun x y => P.μ _ x y) (term_congr _ _ _ _ _ ?_) (term_congr _ _ _ _ _ ?_) <;>
        funext t <;> apply Fin.ext <;> simp only [Function.comp, CrystallineSemistableComparison.Auxff.sa_val, front, back, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd, Fin.val_succ, Fin.val_last, Fin.val_zero] <;> split_ifs <;> omega
  · rw [smul_smul, ← pow_add, add_eq_zero_iff_eq_neg, ← neg_smul]
    congr 1
    · simp [pow_succ]
    · refine congrArg₂ (fun x y => P.μ _ x y) (term_congr _ _ _ _ _ ?_) (term_congr _ _ _ _ _ ?_) <;>
        funext t <;> apply Fin.ext <;> simp only [Function.comp, CrystallineSemistableComparison.Auxff.sa_val, front, back, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd, Fin.val_succ, Fin.val_last, Fin.val_zero] <;> split_ifs <;> omega
namespace CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
end CrystallineSemistableComparison.Auxff
namespace CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
noncomputable def toCx {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ : C ⥤ ModuleCat.{w} R}
    {F₂ : C ⥤ ModuleCat.{w'} R} {F₃ : C ⥤ ModuleCat.{w''} R} (P : Pairing F₁ F₂ F₃) :
    CxPairing (cx F₁) (cx F₂) (cx F₃) where
  μ h := P.cupC h
  leib h x y := CrystallineSemistableComparison.P.leibniz P h x y
end CrystallineSemistableComparison.Auxff
namespace CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
end CrystallineSemistableComparison.Auxff


