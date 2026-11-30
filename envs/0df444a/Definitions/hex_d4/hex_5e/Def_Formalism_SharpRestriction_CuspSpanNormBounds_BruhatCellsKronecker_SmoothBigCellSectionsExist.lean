-- Prove2me | Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:56:48.077056+00:00
-- url     : https://prove2.me/theorems/d45e3870-c5b2-5d19-a469-5e40826d3a59
-- title:
--   Smooth Big Cell Sections Exist
-- statement:
--   Definitions and structural lemmas for Smooth Big Cell Sections Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Steps
variable (D) (large₂ : SizeData₂ D) (X : TermTie D) (Cw : ℝ) (Y : ∀ u u', LoopTie D large₂ X u u' Cw) (Z : TermLocs D X)
  (cN : D.what₂.Word → D.what₂.Word → ℝ) (Vm : ValMap D.R.k D.R.rS)
def AmplitudeIsBesselCoefficient : Prop :=
  ∀ (u u' : D.what₂.Word), u ≠ u' → ∀ (hT : 0 < Tr D u) (hT' : 0 < Tr D u'),
    ∃ f : ∀ v, MatKR D.R.k D.R.rS → ((localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp),
      IsAmpCoef (Y u u') hT hT' f
def SmoothBigCellSectionsExist : Prop :=
  ∀ (u u' : D.what₂.Word) (hT : 0 < Tr D u) (hT' : 0 < Tr D u') (v : D.what₂.Tau),
    ∃ μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ,
      IsSection D.R.k D.R.rS (localBesselDatumAtRealPlace (Y u u') hT hT' v).z (localBesselDatumAtRealPlace (Y u u') hT hT' v).z' μsec
def DensityBound (Ce : ℝ) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (u u' : D.what₂.Word),
    ∃ (ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp]) (Dsup : ℝ), (∀ p, Irreducible (ϖ p)) ∧ 1 ≤ Dsup ∧ Dsup ≤ 2 ∧
      Dsup ≤ 1 + eSum D Ce ∧
      ∀ γ : D.s.Term u u', D.s.generic γ → Gpt (D.mem u).A.T (D.mem u').A.T (D.s.ptOf γ) ≠ 0 →
        densT (Z δ M hA u u') ϖ γ ≤ Dsup
def ColumnDominationBound : Prop :=
  ∀ (u u' : D.what₂.Word), u ≠ u' → ∀ (hT : 0 < Tr D u) (hT' : 0 < Tr D u')
    (f : ∀ v, MatKR D.R.k D.R.rS → ((localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp)),
    IsAmpCoef (Y u u') hT hT' f →
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p), (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2] →
    GLOB.G2 δ M (Z δ M hA) cN → GLOB.CNT (Z δ M hA u u') (cN u u') →
  ∀ (ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp]) (Dsup : ℝ), (∀ p, Irreducible (ϖ p)) → 0 ≤ Dsup →
    (∀ γ : D.s.Term u u', D.s.generic γ → Gpt (D.mem u).A.T (D.mem u').A.T (D.s.ptOf γ) ≠ 0 →
      densT (Z δ M hA u u') ϖ γ ≤ Dsup) →
  ∀ (L : LatticeDataWithDual D) (Kd : KernelData D), IsLatGLOB D L → PSDK (Kd.K (D.R.rS + 1)) →
    (∀ h h', Kd.K (D.R.rS + 1) h h' = KA δ M (D.mem u).A.T (D.mem u').A.T Dsup (D.R.rS + 1) h h') →
  ∀ cW : ℝ, 0 < cW →
    (∀ w : Point D.host.E (D.R.rS + 1), TotPos (Gpt (D.mem u).A.T (D.mem u').A.T w) →
      n0 (cN u u') (D.mem u).A.T (D.mem u').A.T w * phiA δ M (D.mem u).A.T (D.mem u').A.T w ^ 2 =
        cW * ptWeightG D L.ρ (Tr D u) (Tr D u') w.1) →
  ∃ (ι : Type) (_ : Countable ι) (c : ι → Point D.host.E (D.R.rS + 1) → ℂ),
    RowsAx (fun v => (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp) (fun _ => hsInner)
      (Kd.K (D.R.rS + 1)) (fun h => ptWeightG D L.ρ (Tr D u) (Tr D u') h.1) c
      (fun v h => Vm.V (localBesselDatumAtRealPlace (Y u u') hT hT' v) (f v) (locBlocks D L.ρ v h.1)) ∧
    ENNReal.ofReal (∑' q, formTerm (Y u u') hT hT' Vm f q).re ≤
      ENNReal.ofReal cW *
        SRowForm (fun v => (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp) (fun _ => hsInner)
          (fun h => ptWeightG D L.ρ (Tr D u) (Tr D u') h.1) c
          (fun v h => Vm.V (localBesselDatumAtRealPlace (Y u u') hT hT' v) (f v) (locBlocks D L.ρ v h.1))
def qS : ℝ := ∑' p : PlF D, (Nat.card 𝓀[(D.s.atP p).Fp] : ℝ) ^ (-(D.R.k : ℤ))
def ConstantBoundAlt : Prop :=
  ∀ (u u' : D.what₂.Word), u ≠ u' → ∀ (hT : 0 < Tr D u) (hT' : 0 < Tr D u')
    (f : ∀ v, MatKR D.R.k D.R.rS → ((localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp)),
    IsAmpCoef (Y u u') hT hT' f →
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p), GLOB.CNT (Z δ M hA u u') (cN u u') →
  ∀ L : LatticeDataWithDual D, IsLatGLOB D L → LatAx D (gE D) L →
    (∀ i s, IsBlockSL2Embedding D i s → (L.La i s : Set D.host.E) = La M δ (nu D.R.rS i (i + s - 1)) s ∧
      (L.La' i s : Set D.host.E) = LaP (D := D) (nu D.R.rS i (i + s - 1)) s) →
  ∀ cW : ℝ, 0 < cW →
    (∀ w : Point D.host.E (D.R.rS + 1), TotPos (Gpt (D.mem u).A.T (D.mem u').A.T w) →
      n0 (cN u u') (D.mem u).A.T (D.mem u').A.T w * phiA δ M (D.mem u).A.T (D.mem u').A.T w ^ 2 =
        cW * ptWeightG D L.ρ (Tr D u) (Tr D u') w.1) →
  ∀ μsec : D.what₂.Tau → ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ,
    (∀ v, IsSection D.R.k D.R.rS (localBesselDatumAtRealPlace (Y u u') hT hT' v).z (localBesselDatumAtRealPlace (Y u u') hT hT' v).z' (μsec v)) →
    ENNReal.ofReal ((D.duS u : ℝ) / dimPi (hc := D.hcW) u * cW) *
        jNorm2One (fun v => (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp) (fun _ => hsNormSq)
          D.R.k D.R.rS (Tr D u) (Tr D u') L.κ
          (fun v p => (localBesselDatumAtRealPlace (Y u u') hT hT' v).J (f v) (bigCell D.R.k D.R.rS p.1 (μsec v p.2))) ≤
      ENNReal.ofReal (Real.exp (8 * qS D) * ((D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar))
end Steps
section MassDataStep
variable (D) (large₂ : SizeData₂ D) (X : TermTie D) (Cw : ℝ) (Y : ∀ u u', LoopTie D large₂ X u u' Cw) (Z : TermLocs D X)
  (cN : D.what₂.Word → D.what₂.Word → ℝ)
open Formalism.FourierDecayAlt.S3 in

def ParamsBound : Prop :=
  ∀ (u u' : D.what₂.Word), u ≠ u' → ∀ (hT : 0 < Tr D u) (hT' : 0 < Tr D u')
    (f : ∀ v, MatKR D.R.k D.R.rS → ((localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp)),
    IsAmpCoef (Y u u') hT hT' f →
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p), GLOB.CNT (Z δ M hA u u') (cN u u') →
  ∀ L : LatticeDataWithDual D, IsLatGLOB D L → LatAx D (gE D) L →
    (∀ i s, IsBlockSL2Embedding D i s → (L.La i s : Set D.host.E) = La M δ (nu D.R.rS i (i + s - 1)) s ∧
      (L.La' i s : Set D.host.E) = LaP (D := D) (nu D.R.rS i (i + s - 1)) s) →
  ∀ cW : ℝ, 0 < cW →
    (∀ w : Point D.host.E (D.R.rS + 1), TotPos (Gpt (D.mem u).A.T (D.mem u').A.T w) →
      n0 (cN u u') (D.mem u).A.T (D.mem u').A.T w * phiA δ M (D.mem u).A.T (D.mem u').A.T w ^ 2 =
        cW * ptWeightG D L.ρ (Tr D u) (Tr D u') w.1) →
  ∀ μsec : D.what₂.Tau → ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ,
    (∀ v, IsSection D.R.k D.R.rS (localBesselDatumAtRealPlace (Y u u') hT hT' v).z (localBesselDatumAtRealPlace (Y u u') hT hT' v).z' (μsec v)) →
    ∃ (P : Type) (_ : Fintype P) (B : MassData P), B.Pos ∧ 0 ≤ B.IntN ∧ B.InMass ∧ B.InJacMod ∧ B.InNu ∧ B.InInfinity ∧
      B.InVolumes ∧ B.InLevelS ∧ B.InMasses ∧ B.InColumns ∧ B.InOrdinary ∧ B.InTyped ∧ B.InIndices ∧ B.al⁻¹ ≤ Real.exp (8 * qS D) ∧
      B.d = (D.duS u : ℝ) ∧ B.d' = (D.duS u' : ℝ) ∧ B.Dstar = D.what₂.Dstar ∧ B.dimπ = dimPi (hc := D.hcW) u ∧
      ENNReal.ofReal cW *
        jNorm2One (fun v => (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp) (fun _ => hsNormSq)
          D.R.k D.R.rS (Tr D u) (Tr D u') L.κ
          (fun v p => (localBesselDatumAtRealPlace (Y u u') hT hT' v).J (f v) (bigCell D.R.k D.R.rS p.1 (μsec v p.2))) =
        ENNReal.ofReal (B.n0c / B.al * (B.IntN / (B.c0 * B.c0')))
end MassDataStep
section RowsLemmas
open Finset
open scoped ComplexOrder
end RowsLemmas
section RowsAbstract
open Finset
open scoped ComplexOrder
variable {P ι : Type}
variable {Tau : Type} [Fintype Tau] (HSv : Tau → Type) (ip : ∀ v, HSv v → HSv v → ℂ) (n : P → ℝ) (c c0 : ι → P → ℂ)
  (V : ∀ v, P → HSv v) (cW : ℝ)
end RowsAbstract
section RowsStep
open Finset
open scoped ComplexOrder
variable (D) (large₂ : SizeData₂ D) (X : TermTie D) (Cw : ℝ) (Y : ∀ u u', LoopTie D large₂ X u u' Cw) (Z : TermLocs D X)
  (cN : D.what₂.Word → D.what₂.Word → ℝ) (Vm : ValMap D.R.k D.R.rS)
def ColumnDecomposition : Prop :=
  ∀ (u u' : D.what₂.Word), u ≠ u' → ∀ (hT : 0 < Tr D u) (hT' : 0 < Tr D u')
    (f : ∀ v, MatKR D.R.k D.R.rS → ((localBesselDatumAtRealPlace (Y u u') hT hT' v).Wq →L[ℂ] (localBesselDatumAtRealPlace (Y u u') hT hT' v).Wp)),
    IsAmpCoef (Y u u') hT hT' f →
  ∃ (ι : Type) (_ : Countable ι) (c0 : ι → Point D.host.E (D.R.rS + 1) → ℂ),
    (∀ ρ w, c0 ρ w ≠ 0 → Gpt (D.mem u).A.T (D.mem u').A.T w ≠ 0 ∧ TotPos (Gpt (D.mem u).A.T (D.mem u').A.T w) ∧
      0 < ptWeightG D (rhoReal D) (Tr D u) (Tr D u') w.1) ∧
    (∀ (R : Finset ι) (J : Type) [Fintype J] (w : J → Point D.host.E (D.R.rS + 1)),
      (∀ x, Gpt (D.mem u).A.T (D.mem u').A.T (w x) ≠ 0) →
      (Matrix.of fun x y => Kgs D.s u u' (w x) (w y) - ∑ ρ ∈ R, c0 ρ (w x) * star (c0 ρ (w y))).PosSemidef) ∧
    (∀ ρ, Summable fun w : Point D.host.E (D.R.rS + 1) => ‖c0 ρ w‖ *
      ∏ v, Real.sqrt (hsInner (Vm.V (localBesselDatumAtRealPlace (Y u u') hT hT' v) (f v) (locBlocks D (rhoReal D) v w.1))
        (Vm.V (localBesselDatumAtRealPlace (Y u u') hT hT' v) (f v) (locBlocks D (rhoReal D) v w.1))).re) ∧
    ENNReal.ofReal (∑' q, formTerm (Y u u') hT hT' Vm f q).re ≤
      ∑' ρ, ENNReal.ofReal (∑' q : Point D.host.E (D.R.rS + 1) × Point D.host.E (D.R.rS + 1),
        c0 ρ q.1 * star (c0 ρ q.2) *
          ∏ v, hsInner (Vm.V (localBesselDatumAtRealPlace (Y u u') hT hT' v) (f v) (locBlocks D (rhoReal D) v q.1.1))
            (Vm.V (localBesselDatumAtRealPlace (Y u u') hT hT' v) (f v) (locBlocks D (rhoReal D) v q.2.1))).re
end RowsStep
section Dens
variable (D) (X : TermTie D) (Z : TermLocs D X)
def PrimeSumStep (Ce : ℝ) : Prop :=
  Summable (fun p : PlF D => (Nat.card 𝓀[(D.s.atP p).Fp] : ℝ) ^ (-((D.R.k : ℤ) - 2 * D.R.rS - 2))) ∧
  Real.exp (4 * ∑' p : PlF D, (Nat.card 𝓀[(D.s.atP p).Fp] : ℝ) ^ (-((D.R.k : ℤ) - 2 * D.R.rS - 2))) ≤ 2 ∧
  Real.exp (4 * ∑' p : PlF D, (Nat.card 𝓀[(D.s.atP p).Fp] : ℝ) ^ (-((D.R.k : ℤ) - 2 * D.R.rS - 2))) ≤ 1 + eSum D Ce
end Dens
end Formalism.MainNotions.BridgeLemma
end


