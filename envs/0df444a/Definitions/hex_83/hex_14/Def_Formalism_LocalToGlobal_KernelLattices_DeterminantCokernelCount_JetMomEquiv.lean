-- Prove2me | Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
-- name    : Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:38:09.783315+00:00
-- url     : https://prove2.me/theorems/83143692-0b8d-41ab-8704-bb63987f1c1d
-- title:
--   Jet Mom Equiv
-- statement:
--   Definitions and structural lemmas for Jet Mom Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Ker.I3.JetMomEq
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.Ker.I3.JetMomA
section Clauses
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ) {q : ℕ} [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q]) {N N' r : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
  (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (μ : Meas q r)
def TranslateJetMomentLawAnyIdempotentLevel : Prop :=
  ∀ (n m : ℕ) (ε : 𝓞 D.host.K), IsIdem D lam m ε → 2 * n ≤ m → ∀ yt : Fin r → Fin (q ^ n),
    ∀ (k : ℕ) (y : Fin k → Matrix (Fin N') (Fin N) D.host.E) (g : C(Fin r → ℤ_[q], ℂ_[q])),
      (∀ a, g a = lamC lam (kap D B.tor (vecZ D B.tor δ q n b a) (liftY D B.tor δ q n ε b yt)) *
        ∏ j, pairN D lam Ω b (y j) a) →
      jet D lam y (pSer D lam (Wop D B.tor q (liftY D B.tor δ q n ε b yt) (B.eNat χ N N' L L'))) = μ g
def LocallyConstantJetMomentLawAnyIdempotentLevel : Prop :=
  ∀ (n m : ℕ) (ε : 𝓞 D.host.K), IsIdem D lam m ε → 2 * n ≤ m →
    ∀ Φ : LocallyConstant (Fin r → ℤ_[q]) ℂ, (∀ a, Φ a ∈ Qbar) → FactorsMod n Φ →
    ∀ (k : ℕ) (y : Fin k → Matrix (Fin N') (Fin N) D.host.E) (g : C(Fin r → ℤ_[q], ℂ_[q])),
      (∀ a, g a = lamC lam (Φ a) * ∏ j, pairN D lam Ω b (y j) a) →
      jet D lam y (pSer D lam (XiF D B.tor δ q n ε b Φ (B.eNat χ N N' L L'))) = μ g
end Clauses
section Stmts
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ) {q : ℕ} [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q])
def MomB : Prop :=
  ∃ Ω : ℂ_[q], ‖Ω‖ = 1 ∧
    ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
      (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E),
      admitted D N N' L L' → NNBasis D B.tor δ q L L' b →
      ∃ μ : Meas q r, TranslateJetMomentLawAnyIdempotentLevel B χ lam Ω L L' b μ ∧ LocallyConstantJetMomentLawAnyIdempotentLevel B χ lam Ω L L' b μ
def MomBN : Prop :=
  ∃ Ω : ℂ_[q], IsOmP lam B.tor.abelian₂ Ω ∧
    ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
      (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E),
      admitted D N N' L L' → NNBasis D B.tor δ q L L' b →
      ∃ μ : Meas q r, ‖μ‖ ≤ 1 ∧ TranslateJetMomentLawAnyIdempotentLevel B χ lam Ω L L' b μ ∧ LocallyConstantJetMomentLawAnyIdempotentLevel B χ lam Ω L L' b μ
def LiftIndep : Prop :=
  ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), admitted D N N' L L' → NNBasis D B.tor δ q L L' b →
    ∀ (n m m' : ℕ) (ε ε' : 𝓞 D.host.K), IsIdem D lam m ε → IsIdem D lam m' ε' → 2 * n ≤ m → 2 * n ≤ m' →
    ∀ yt : Fin r → Fin (q ^ n),
      Wop D B.tor q (liftY D B.tor δ q n ε b yt) (B.eNat χ N N' L L') =
        Wop D B.tor q (liftY D B.tor δ q n ε' b yt) (B.eNat χ N N' L L') ∧
      (∀ a : Fin r → ℤ_[q], kap D B.tor (vecZ D B.tor δ q n b a) (liftY D B.tor δ q n ε b yt) =
        kap D B.tor (vecZ D B.tor δ q n b a) (liftY D B.tor δ q n ε' b yt)) ∧
      (∀ a : Fin r → Fin (q ^ n), kap D B.tor (vecN D B.tor δ q n b a) (liftY D B.tor δ q n ε b yt) =
        kap D B.tor (vecN D B.tor δ q n b a) (liftY D B.tor δ q n ε' b yt))
variable (D) in

def IdemEx : Prop := ∀ m : ℕ, ∃ ε : 𝓞 D.host.K, IsIdem D lam m ε
end Stmts
section Zero
variable {D : D7} {q : ℕ} [Fact q.Prime]
end Zero
section Imp
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ) {q : ℕ} [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q]) {N N' r : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
  (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (μ : Meas q r)
end Imp
section Rec
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ)
end Rec
section Merged
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) {q : ℕ} [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q]) {N N' r : ℕ} (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (μ : Meas q r)
  (G : VC D N N' → ℂ)
def MomEG : Prop :=
  ∀ (m : ℕ) (y : Fin m → Matrix (Fin N') (Fin N) D.host.E) (g : C(Fin r → ℤ_[q], ℂ_[q])),
    (∀ a, g a = ∏ j, pairN D lam Ω b (y j) a) → jet D lam y (pSer D lam G) = μ g
def FirstMomentVectorLaw : Prop :=
  ∀ (n : ℕ) (ε : 𝓞 D.host.K), IsIdem D lam (2 * n + 2) ε → ∀ yt : Fin r → Fin (q ^ n),
    ∀ (m : ℕ) (y : Fin m → Matrix (Fin N') (Fin N) D.host.E) (g : C(Fin r → ℤ_[q], ℂ_[q])),
      (∀ a, g a = lamC lam (kap D B.tor (vecZ D B.tor δ q n b a) (liftY D B.tor δ q n ε b yt)) *
        ∏ j, pairN D lam Ω b (y j) a) →
      jet D lam y (pSer D lam (Wop D B.tor q (liftY D B.tor δ q n ε b yt) G)) = μ g
def LocallyConstantJetMomentLawForVector : Prop :=
  ∀ (n : ℕ) (ε : 𝓞 D.host.K), IsIdem D lam (2 * n + 2) ε →
    ∀ Φ : LocallyConstant (Fin r → ℤ_[q]) ℂ, (∀ a, Φ a ∈ Qbar) → FactorsMod n Φ →
    ∀ (m : ℕ) (y : Fin m → Matrix (Fin N') (Fin N) D.host.E) (g : C(Fin r → ℤ_[q], ℂ_[q])),
      (∀ a, g a = lamC lam (Φ a) * ∏ j, pairN D lam Ω b (y j) a) →
      jet D lam y (pSer D lam (XiF D B.tor δ q n ε b Φ G)) = μ g
end Merged
variable (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ) (q : ℕ) [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q])
def MomComb : Prop :=
  ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
    admitted D N N' L L' →
    ∀ (m : ℕ) (t : Fin m → VC D N N') (L₁ : Fin m → Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (L₁' : Fin m → Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
      (∀ k, TorsPrime D q (La D B.tor L L') (t k)) →
      (∀ k, admitted D N N' (L₁ k) (L₁' k) ∧ EqAt D q L (L₁ k) ∧ EqAt D q L' (L₁' k)) →
      ∃ s : ℕ, 0 < s ∧ Nat.Coprime s q ∧ ∀ c : Fin m → ℂ, (∀ k, c k ∈ Qbar ∧ ‖lamC lam (c k)‖ ≤ 1) →
        ∀ (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), NNBasis D B.tor δ q L L' b →
          (∀ i, ∃ x ∈ La D B.tor L L', δ • embV D B.tor (b i) = s • x) →
          ∃ μ : Meas q r, ‖μ‖ ≤ 1 ∧
            MomEG lam Ω b μ (fun z => ∑ k, c k * U D B.tor (t k) (B.eNat χ N N' (L₁ k) (L₁' k)) z) ∧
            FirstMomentVectorLaw B lam Ω b μ (fun z => ∑ k, c k * U D B.tor (t k) (B.eNat χ N N' (L₁ k) (L₁' k)) z) ∧
            LocallyConstantJetMomentLawForVector B lam Ω b μ (fun z => ∑ k, c k * U D B.tor (t k) (B.eNat χ N N' (L₁ k) (L₁' k)) z)
def MomSplitR : Prop :=
  ∃ Ω : ℂ_[q], IsOmP lam B.tor.abelian₂ Ω ∧
    (∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
      (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E),
      admitted D N N' L L' → NNBasis D B.tor δ q L L' b →
      ∃ μ : Meas q r, ‖μ‖ ≤ 1 ∧ MomE B χ lam Ω L L' b μ ∧ TranslateJetMomentLaw B χ lam Ω L L' b μ ∧ LocallyConstantJetMomentLaw B χ lam Ω L L' b μ) ∧
    MomComb D cc δ B χ q lam Ω
def JetMomR : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ χ : IdE D → ℂ, IsChi D χ →
    ∀ (q : ℕ) [Fact q.Prime], JetMomA.SplitK D q → Nat.Coprime (Ideal.absNorm cc) q →
    ∀ lam : Qbar →+* ℂ_[q],
      IntSplit D cc δ B χ q lam ∧ MomSplitR D cc δ B χ q lam ∧ MomentLawUnderBasisChange B χ lam
end Formalism.L2.Ker.I3.JetMomEq


