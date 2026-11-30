-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.symEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:57:00.408154+00:00
-- url     : https://prove2.me/submissions/51ccfdd9-d9ff-4ae8-880e-060acb163f9d

import Definitions.hex_14.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_IsSymb
import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution (h1 : SecEx) (h2 : PSymb) (h3 : PCoc) (h4 : PRed) (h5 : PLev) (h6 : PDist) (h7 : PIsog) (h8 : PTop) : SymEx := by
  intro Ω _ _ _ ε X l c d hl hc hd hc6 hd6
  have hpos : ∀ n : ℕ, 0 < l ^ n := fun n => pow_pos hl.pos n
  let t : (n : ℕ) → X.K → X.K → Pt X (l ^ n) := fun n => Classical.choose (h1 Ω ε X (l ^ n) (hpos n))
  have ht : ∀ n, IsSec X (l ^ n) (t n) := fun n => Classical.choose_spec (h1 Ω ε X (l ^ n) (hpos n))
  haveI : ∀ M : ℕ, Nonempty (Gal(Ω/ℚ) → Fam X M) := fun M => ⟨fun _ _ _ => 1⟩
  let w : ℕ → (M : ℕ) → Gal(Ω/ℚ) → Fam X M := fun n M =>
    Classical.epsilon (fun w' => IsSymb X (l ^ n) c d M (t n) w')
  have hw : ∀ n M, Lv c d M → IsSymb X (l ^ n) c d M (t n) (w n M) := fun n M hM =>
    Classical.epsilon_spec (h2 Ω ε X (l ^ n) c d M (hpos n) hc hd hc6 hd6 hM (t n) (ht n))
  have hLv : ∀ k M : ℕ, Lv c d (k * M) → Lv c d M := by
    rintro k M ⟨h0, hcM, hdM⟩
    exact ⟨Nat.pos_of_mul_pos_left h0, Nat.Coprime.coprime_mul_left_right hcM,
      Nat.Coprime.coprime_mul_left_right hdM⟩
  refine ⟨w, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n M hM
    exact h3 Ω ε X (l ^ n) c d M (hpos n) hc hd hc6 hd6 hM (t n) (w n M) (ht n) (hw n M hM)
  · intro n M hM
    have key : ∀ m' : ℕ, m' = l * l ^ n → ∀ (t' : X.K → X.K → Pt X m') (w' : Gal(Ω/ℚ) → Fam X M),
        IsSec X m' t' → IsSymb X m' c d M t' w' → Coh X (l ^ n) M w' (w n M) := by
      rintro m' rfl t' w' ht' hw'
      exact h4 Ω ε X l (l ^ n) c d M hl.pos (hpos n) hc hd hc6 hd6 hM t' (t n) w' (w n M) ht' (ht n) hw'
        (hw n M hM)
    exact key (l ^ (n + 1)) (pow_succ' l n) (t (n + 1)) (w (n + 1) M) (ht (n + 1)) (hw (n + 1) M hM)
  · intro n k M hkM
    exact h5 Ω ε X (l ^ n) c d k M (hpos n) hc hd hc6 hd6 hkM (t n) (w n (k * M)) (w n M) (ht n)
      (hw n (k * M) hkM) (hw n M (hLv k M hkM))
  · intro n k M _ _ hkM
    exact h6 Ω ε X (l ^ n) c d k M (hpos n) hc hd hc6 hd6 hkM (t n) (w n (k * M)) (w n M) (ht n)
      (hw n (k * M) hkM) (hw n M (hLv k M hkM))
  · intro n k M _ _ hkM
    exact h7 Ω ε X (l ^ n) c d k M (hpos n) hc hd hc6 hd6 hkM (t n) (w n (k * M)) (w n M) (ht n)
      (hw n (k * M) hkM) (hw n M (hLv k M hkM))
  · intro n k M M' hM hk hM' hkM hlM x y hxy x' y' hx' hy'
    exact h8 Ω ε X l n c d k M M' hl hc hd hc6 hd6 hM hk hM' hkM hlM (t n) (w n M) (ht n) (hw n M hM)
      x y hxy x' y' hx' hy'
end UpperTheory.V.Z.Kato.Sym
