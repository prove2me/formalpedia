-- Prove2me | Definitions.hex_e2.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IntegralCoordinatesNorm
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IntegralCoordinatesNorm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:37:26.445282+00:00
-- url     : https://prove2.me/theorems/e25054a6-ff12-53a2-9f43-b26ad9a9453e
-- title:
--   Integral Coordinates Norm
-- statement:
--   Definitions and structural lemmas for Integral Coordinates Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/IntegralCoordinatesNorm.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_cf.hex_93.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_IntegralLeaf_LeafINTFree
import Definitions.hex_34.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_ArchimedeanLeaf_LeafARCHFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts (NonArchimedeanDefectBound ArchimedeanHeightBound)
namespace GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm
def del_vw {K : Type} [Field K] [NumberField K] (S : Finset ℕ) (del_vp : ℕ → ℝ) (w : Formalism.PairingDivisionLocalBalance.Pl K) : ℝ :=
  ∑ l ∈ S, del_vp l * (Formalism.DivisionValues.vw w (l : K) : ℝ)
def bInt (C : ℝ) (f N : ℕ) (B L : ℝ) (Q : ℕ) : ℝ :=
  C * f * (2 * (N : ℝ)) * Real.log ((f : ℝ) * (2 * (N : ℝ))) + C * f * (2 * (N : ℝ)) * B * L +
    C * f * (2 * (N : ℝ)) ^ 2 * B * Real.log Q
def bArch (C : ℝ) (f N : ℕ) (B L : ℝ) (Q : ℕ) : ℝ :=
  C * f * (2 * (N : ℝ)) * B * (L + Real.log (B * (2 * (N : ℝ)))) +
    C * f * (N : ℝ) ^ 2 * (L + Real.log ((f : ℝ) * (2 * (N : ℝ)) * B)) + C * (N : ℝ) ^ 2 * Real.log Q
def Curve (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ t0 : ℂ) : Prop :=
  Crv D cc δ ∧ GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0
def IsNorm (D : D7) (A : Set (Ideal (𝓞 D.host.K))) (N : ℕ) (B : ℝ) (Q : ℕ) (x : ℂ) : Prop :=
  ∃ cc ∈ A, ∃ δ t0 : ℂ, Curve D cc δ t0 ∧ ∃ P : Pair D cc δ t0 Q, P.Small N B ∧ x = (P.norm : ℂ)
def Sizes (D : D7) (N : ℕ) (B L : ℝ) (Q : ℕ) : Prop :=
  1 ≤ N ∧ 1 ≤ B ∧ GoodLevel D Q ∧ Real.log D.host.rdE ≤ L
def Del (S : Finset ℕ) (del_vp : ℕ → ℝ) (b : ℝ) : Prop :=
  (∀ l ∈ S, l.Prime) ∧ (∀ l, 0 ≤ del_vp l) ∧ (∀ l, l ∉ S → del_vp l = 0) ∧ ∑ l ∈ S, del_vp l * Real.log l ≤ b
def NormsInt (D : D7) (A : Set (Ideal (𝓞 D.host.K))) (N : ℕ) (B : ℝ) (Q : ℕ) (S : Finset ℕ) (del_vp : ℕ → ℝ) (b : ℝ) :
    Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (emb : K →+* ℂ) (ι : Type) (zA zA' : ι → K),
    (∀ ij, IsNorm D A N B Q (emb (zA ij)) ∧ IsNorm D A N B Q (emb (zA' ij))) →
    (∀ ij, zA ij ≠ 0 ∧ zA' ij ≠ 0) →
    NonArchimedeanDefectBound (del_vw S del_vp) zA zA' b
def IntOver (D : D7) {N : ℕ} (l : ℕ) (h : GA D N) : Prop :=
  ∃ k ∈ intG D N, TrivAt D l ((h * k⁻¹ : GA D N) : GL (Fin N) (AE D))
def CoordsInt (D : D7) (A : Set (Ideal (𝓞 D.host.K))) (N : ℕ) (B : ℝ) (Q : ℕ) (del_vp : ℕ → ℝ) : Prop :=
  ∀ cc ∈ A, ∀ δ t0 : ℂ, Curve D cc δ t0 → ∀ (l : ℕ) [Fact l.Prime], Nat.Coprime (Ideal.absNorm cc) l →
    ∀ Q' : ℕ, GoodLevel D Q' → Nat.Coprime Q' l → ∀ P : Pair D cc δ t0 (Q * Q'), P.Small N B →
      (∀ h : GA D P.d, ∃ γ ∈ ratG D P.d, ∃ j ∈ P.J, IntOver D l (γ * h * j)) ∧
      (∀ h : GA D P.d, gam D P.J h ≠ 0 ∧ (padicValNat l (gam D P.J h) : ℝ) ≤ del_vp l) ∧
      ∀ h : GA D P.d, IntOver D l h → ∀ T, ∃ hz : P.coord h T ∈ Qbar,
        ∀ lam : Qbar →+* ℂ_[l], ‖lam ⟨P.coord h T, hz⟩‖ ≤ (l : ℝ) ^ del_vp l
def IntUnder (H : D7 → Prop) (A : ∀ D : D7, Set (Ideal (𝓞 D.host.K))) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, H D → ∀ (N : ℕ) (B L : ℝ) (Q : ℕ), Sizes D N B L Q →
    ∃ (S : Finset ℕ) (del_vp : ℕ → ℝ), Del S del_vp (bInt C (fF D) N B L Q) ∧
      NormsInt D (A D) N B Q S del_vp (bInt C (fF D) N B L Q)
def IntFullUnder (H : D7 → Prop) (A : ∀ D : D7, Set (Ideal (𝓞 D.host.K))) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, H D → ∀ (N : ℕ) (B L : ℝ) (Q : ℕ), Sizes D N B L Q →
    ∃ (S : Finset ℕ) (del_vp : ℕ → ℝ), Del S del_vp (bInt C (fF D) N B L Q) ∧
      CoordsInt D (A D) N B Q del_vp ∧ NormsInt D (A D) N B Q S del_vp (bInt C (fF D) N B L Q)
def ArchUnder (H : D7 → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, H D → ∀ (N : ℕ) (B L : ℝ) (Q : ℕ), Sizes D N B L Q →
    Real.log D.host.d ≤ L → |logDerivativeAtOne D| ≤ L →
    ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (emb : K →+* ℂ) (ι : Type) (zA zA' : ι → K),
      (∀ ij, IsNorm D Set.univ N B Q (emb (zA ij)) ∧ IsNorm D Set.univ N B Q (emb (zA' ij))) →
      ArchimedeanHeightBound zA zA' (bArch C (fF D) N B L Q)
def INT : Prop := IntUnder (fun _ => True) (fun _ => {⊤})
def INTFull : Prop := IntFullUnder (fun _ => True) (fun _ => {⊤})
def INTAll : Prop := IntUnder (fun _ => True) (fun _ => Set.univ)
def ARCH : Prop := ArchUnder (fun _ => True)
def NormAlg : Prop :=
  ∀ (D : D7) (N : ℕ) (B : ℝ) (Q : ℕ) (x : ℂ), GoodLevel D Q → IsNorm D Set.univ N B Q x → x ∈ Qbar
def IntArch : Prop := INT ∧ ARCH
end GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm


