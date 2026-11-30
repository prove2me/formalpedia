-- Prove2me | Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:55:25.020229+00:00
-- url     : https://prove2.me/theorems/cafd8b2a-ab27-5336-a093-99987feba6ff
-- title:
--   SBStar
-- statement:
--   Definitions and structural lemmas for SBStar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SBStar.lean

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB
def WSys (R : Type) [CommRing R] (k j : ℕ) (a : ∀ n : ℕ, Chn (GL (Fin n) R) (k + 1) →ₗ[ℝ] ℝ) : Prop :=
  (∀ n z, IsBd z → a n z = 0) ∧
  (∀ n n' (h : n ≤ n') z, IsCyc z → a n' (cmap (stab R n n' h) (k + 1) z) = a n z) ∧
  ∀ d n z, 1 ≤ d → IsCyc z → a (d * n) (cmap (psi R d n) (k + 1) z) = (d : ℝ) ^ j * a n z
def SWt : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ), Odd k → ∀ ω : Form (HS L N) (k + 1), (∀ g, FInv ω g) →
    ∃ a : ℕ → ∀ n : ℕ, Chn (Gm L n) (k + 1) →ₗ[ℝ] ℝ, (∀ j ∈ Finset.Icc 2 (k + 1), WSys (𝓞 L) k j (a j)) ∧
      ∀ z : Chn (Gm L N) (k + 1), IsCyc z →
        ev (emb L N) (intP ω) (one L N) z = ∑ j ∈ Finset.Icc 2 (k + 1), a j N z
def SSurj : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ k : ℕ, k + 1 < nrComplexPlaces L → ∀ n₀ : ℕ,
    ∃ N, n₀ ≤ N ∧ ∀ c : (Fin (k + 2) → Gm L N) → ℝ, Inv (MonoidHom.id (Gm L N)) c → dC c = 0 →
      ∃ ω : Form (HS L N) (k + 1), (∀ g, FInv ω g) ∧ ∀ z : Chn (Gm L N) (k + 1), IsCyc z →
        ev (MonoidHom.id (Gm L N)) c 1 z = ev (emb L N) (intP ω) (one L N) z
def lev (l n : ℕ) : ℕ → ℕ
  | 0 => n
  | t + 1 => l * lev l n t
def zSeq (R : Type) [CommRing R] {l : ℕ} (hl : 0 < l) {n m : ℕ} (x : grpH (GL (Fin n) R) m) :
    ∀ t : ℕ, grpH (GL (Fin (lev l n t)) R) m
  | 0 => x
  | t + 1 => (grpHMap (psi R l (lev l n t)) m).hom (zSeq R hl x t) -
      l ^ (t + 2) • (grpHMap (stab R (lev l n t) (l * lev l n t) (Nat.le_mul_of_pos_left _ hl)) m).hom (zSeq R hl x t)
def BStar : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ k : ℕ, Odd k → ∀ (l : ℕ) (hl : 2 ≤ l),
    ∃ d : ℕ, 0 < d ∧ ¬l ^ 2 ∣ d ∧ ∀ n : ℕ, 2 * (k + 1) + 4 ≤ n → ∀ x : grpH (Gm L n) (k + 1),
      ∃ r : ℕ, r ≠ 0 ∧
        r • (grpHMap (psi (𝓞 L) d (lev l n k)) (k + 1)).hom (zSeq (𝓞 L) (by omega : 0 < l) x k) = 0
def SBStar : Prop := SChain → SSep → SBridge → SStab → SSurj → SWt → BStar
end PositivityTheory.KB
end


