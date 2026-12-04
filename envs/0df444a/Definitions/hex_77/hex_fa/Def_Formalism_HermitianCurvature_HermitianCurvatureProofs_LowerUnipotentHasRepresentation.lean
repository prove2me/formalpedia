-- Prove2me | Definitions.hex_77.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerUnipotentHasRepresentation
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerUnipotentHasRepresentation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T11:56:18.171032+00:00
-- url     : https://prove2.me/theorems/77fae771-dc5b-5556-a1a2-790007a4b2a3
-- title:
--   Lower Unipotent Has Representation
-- statement:
--   Definitions and structural lemmas for Lower Unipotent Has Representation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowerUnipotentHasRepresentation.lean

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
namespace TW
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
abbrev Ix (k r : ℕ) := Fin (mdim k r (Fin.last r))
abbrev pL (k r : ℕ) (j : Ix k r) : Fin (2 * r + k + 1) := posL k r (Fin.last r) j
def un (k r : ℕ) (p : Ix k r × Ix k r) : Q.Mx k r := Matrix.single (pL k r p.1) (pL k r p.2) 1
abbrev FC (k r : ℕ) := List (ℂ × List (Ix k r × Ix k r))
section words
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Q.Mx k r)}
def ev (L : FC k r) (F : Q.Mx k r → E) (g : Q.Mx k r) : E :=
  L.foldr (fun p acc => acc + p.1 • wordR (p.2.map (un k r)) F g) 0
def pre (q : Ix k r × Ix k r) (L : FC k r) : FC k r := L.map fun p => (p.1, q :: p.2)
def sc (u : ℂ) (L : FC k r) : FC k r := L.map fun p => (u * p.1, p.2)
def topL (u : ℂ) (q : Ix k r × Ix k r) (L : FC k r) : FC k r :=
  (if pL k r q.1 = pL k r q.2 then sc u L else []) ++ pre q L
def foldL (Qs : List (ℂ × (Ix k r × Ix k r))) : FC k r := Qs.foldr (fun t L => topL t.1 t.2 L) [(1, [])]
def QL {t : ℕ} (a b : Fin t → Ix k r) (u : ℂ) (σ : Equiv.Perm (Fin t)) : List (ℂ × (Ix k r × Ix k r)) :=
  List.ofFn fun l : Fin t => (u - ((l : ℕ) : ℂ), (a (σ l), b l))
end words
def AnnulusPolynomial (TT : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin 3) ℂ, ∀ ζ : ℂ, TT < Complex.normSq ζ → f ζ = MvPolynomial.eval ![ζ, conj ζ, sig TT ζ] p
section sec
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}
end sec
abbrev Fam (k r : ℕ) := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E], (Q.Mx k r → E) → ℂ → E
def HasRep (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (Φ : Fam k r) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (κ : ι → ℂ → ℂ) (w : ι → List (Ix k r × Ix k r)),
    (∀ i, AnnulusPolynomial (Tz k r z * Tz k r z') (κ i)) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (F : Q.Mx k r → E),
      Q.SmoothLev k r (Fin.last r) (Dp k r z z') F → ∀ ζ : ℂ, Tz k r z * Tz k r z' < Complex.normSq ζ →
        Φ E F ζ = ∑ i, κ i ζ • wordR ((w i).map (un k r)) F (mu0 k r z z' ζ)
section rep
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}
end rep
end TW
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP


