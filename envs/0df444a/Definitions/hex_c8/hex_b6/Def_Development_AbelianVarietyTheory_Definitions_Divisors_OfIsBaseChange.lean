-- Prove2me | Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfIsBaseChange
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_OfIsBaseChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T13:47:47.034722+00:00
-- url     : https://prove2.me/theorems/c8b69138-18b1-5a39-b753-d755f8adbb6e
-- title:
--   Of Is Base Change
-- statement:
--   Definitions and structural lemmas for Of Is Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OfIsBaseChange.lean

import Mathlib
import Definitions.hex_9e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableAutomorphicSpace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_71.hex_b9.Thm_GlobalTheory_SmGL_Segment_Linked_inert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.UG Formalism.BasicNotions
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.PRep
namespace GlobalTheory.ResW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
def rootPow (Λ : Fin N → ℝ) (r : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, if h : (i : ℕ) + 1 < N then (r i / r ⟨i + 1, h⟩) ^ Λ i else 1
def Bd (Λ : Fin N → ℝ) (f : GA E N → ℂ) : Prop :=
  ∀ Ω : Set (GL (Fin N) (Cinf E)), IsCompact Ω → ∀ t : ℝ, 0 < t → ∃ C : ℝ, ∀ (r : Fin N → ℝ) (d : GL (Fin N) (Cinf E)),
    (∀ i, 0 < r i) → (∀ i j : Fin N, (j : ℕ) = i + 1 → t * r j ≤ r i) →
    d.val = Matrix.diagonal (fun i => fun _ => (r i : ℂ)) → ∏ i, r i = 1 → ∀ c ∈ Ω, ‖f (infGL E N (d * c))‖ ≤ C * rootPow Λ r
def BdD (Λ : Fin N → ℝ) (φ : Sm E N) : Prop := ∀ l : List (Lie E N), Bd Λ ((l.map (lie E N)).prod φ).1
def locR (N : ℕ) (w : HeightOneSpectrum (𝓞 E)) : Representation ℂ (GL (Fin N) (w.adicCompletion E)) (Sm E N) :=
  (finRep E N).comp (locGL E N w)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField in

def LocMap (V : Submodule ℂ (Sm E N)) (w : HeightOneSpectrum (𝓞 E)) {n : ℕ}
    (y : Fin n → GlobalTheory.LocGL.IrrGL (w.adicCompletion E)) (hd : ∑ i, (y i).1 = N) : Prop :=
  ∃ b : Sm E N →ₗ[ℂ] GlobalTheory.SmGL.IndSp (GlobalTheory.SmGL.stdBlocks (fun i => (y i).1) hd) (GlobalTheory.SmGL.piTensor fun i => (y i).rep),
    (∃ φ ∈ V, b φ ≠ 0) ∧ ∀ φ ∈ V, ∀ g, b (locR N w g φ) = GlobalTheory.LocGL.prodIrr y hd g (b φ)
section CM
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
structure IsBCW (π : Submodule ℂ (UA L n → ℂ)) {c : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n)
    (V : ∀ i, Submodule ℂ (Sm L (N i)))
    (σ : ∀ i (w : HeightOneSpectrum (𝓞 L)), SmIrr (GL (Fin (N i)) (w.adicCompletion L)))
    (m : Fin c → (L →+* ℂ) → Multiset ℂ) : Prop where
  pos : ∀ i, 0 < N i
  discrete : ∀ i, IsDiscrete (V i)
  loc : ∀ i w, IsLocCompGL (V i) w (σ i w)
  inf : ∀ i τ, HasInfCharGL (V i) τ (m i τ)
  unram : ∀ w, IsUnramU π w → GlobalTheory.LGrp.IsSpherical (locProd h w (σ · w)) (GlobalTheory.LFun.KGL w n)
  inert : ∀ (w : HeightOneSpectrum (𝓞 L)) (s : w.adicCompletion L →+* w.adicCompletion L) (ϖ : w.adicCompletion L)
    (q : ℕ), (∀ x : L, s (algebraMap L _ x) = algebraMap L _ (IsCMField.complexConj L x)) → IsUnramInv ϖ s q →
    ∀ α, HasSatAt π w s ϖ q α → GlobalTheory.LFun.HasSatGL w (locProd h w (σ · w)) (GlobalTheory.LGrp.bcParam n α)
  split : ∀ w, IsSplitAt w → IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) (locProd h w (σ · w))
  weight : ∀ τ lam, HasWeightAt π τ lam → ∑ i, m i τ = infOfWeight lam
end CM
def BCSpehU : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L],
    (∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield L)) w.asIdeal) →
    ∀ n : ℕ, 1 ≤ n → ∀ π : Submodule ℂ (UA L n → ℂ), IsAutRepU π →
      ∃ (c : ℕ) (N : Fin c → ℕ) (h : ∑ i, N i = n) (V : ∀ i, Submodule ℂ (Sm L (N i)))
        (σ : ∀ i (w : HeightOneSpectrum (𝓞 L)), SmIrr (GL (Fin (N i)) (w.adicCompletion L)))
        (m : Fin c → (L →+* ℂ) → Multiset ℂ), IsBCW π h V σ m ∧
        ∀ i, ∃ (a d : ℕ) (P : CuspSub L a), SpehShape (V i) P d ∧ P.IsCsd
end GlobalTheory.ResW
end


