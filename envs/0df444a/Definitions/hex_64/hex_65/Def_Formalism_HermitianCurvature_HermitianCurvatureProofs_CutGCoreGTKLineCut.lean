-- Prove2me | Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:30:47.951387+00:00
-- url     : https://prove2.me/theorems/6465ae70-6007-4f4d-8781-4bc2fe5f8eab
-- title:
--   Cut GCore GTKLine Cut
-- statement:
--   Definitions and structural lemmas for Cut GCore GTKLine Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTKLineCut.lean

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
section preds
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
def CapEig (P : M.Par) (π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)) (Fr : Fin (P.k - 1) → Fin (2 * P.r + P.k + 1) → ℂ)
    (ρ : M.Ty P) (X : Wq →L[ℂ] Wp) : Prop :=
  ∀ (Y : ℂ) (v : Wq), X (qdet (Qr.EB π' Fr) (Y + ((P.k : ℂ) - 2) / 2) v) = M.xC P ρ Y • X v
def FibAt (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (π : Q.Mx k r → (Wp →L[ℂ] Wp))
    (π' : Q.Mx k r → (Wq →L[ℂ] Wq)) (g : Q.Mx k r) : Set (Wq →L[ℂ] Wp) :=
  {X | ∀ h ∈ UWset k r z, ∀ h' ∈ UWset k r z', h * g * h' = g → (π h).comp (X.comp (π' h')) = X}
end preds
def KLEig : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq)
    (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))),
    GTHyp P Bs X d → ∀ Qρ : M.Ty P → (Wq →L[ℂ] Wq), KapPt P Bs d Qρ →
    ∀ ζ : ℂ, P.TT < Complex.normSq ζ → ∀ Fr : Fin (P.k - 1) → Fin (2 * P.r + P.k + 1) → ℂ,
      Q.IsFrameOf P.k P.r [(NF.muZ P.k P.r Bs.μsec ζ)⁻¹ *ᵥ Bs.z, Bs.z'] Fr →
    ∀ (ρ : M.Ty P), ∀ E ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ,
      (E.comp (Qρ ρ) = E ↔ CapEig P Bs.π' Fr ρ E)
def KLAtMost : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
    [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ)
    (π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)) (π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)),
    Q.IsPlace P z z' π π' → 2 ≤ P.k → ∀ g : Q.Mx P.k P.r, g ∈ Q.Glev P.k P.r (Fin.last P.r) →
    Q.GGl P.k P.r z z' g ≠ 0 → ∀ Fr : Fin (P.k - 1) → Fin (2 * P.r + P.k + 1) → ℂ,
      Q.IsFrameOf P.k P.r [g⁻¹ *ᵥ z, z'] Fr →
    ∀ (ρ : M.Ty P) (E Z : Wq →L[ℂ] Wp), E ∈ FibAt P.k P.r z z' π π' g → Z ∈ FibAt P.k P.r z z' π π' g →
      CapEig P π' Fr ρ E → CapEig P π' Fr ρ Z → E ≠ 0 → ∃ c : ℂ, Z = c • E
def KLExists : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
    [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ)
    (π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)) (π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)),
    Q.IsPlace P z z' π π' → 2 ≤ P.k → ∀ g : Q.Mx P.k P.r, g ∈ Q.Glev P.k P.r (Fin.last P.r) →
    Q.GGl P.k P.r z z' g ≠ 0 → ∀ Fr : Fin (P.k - 1) → Fin (2 * P.r + P.k + 1) → ℂ,
      Q.IsFrameOf P.k P.r [g⁻¹ *ᵥ z, z'] Fr →
    ∀ ρ : M.Ty P, ∃ E ∈ FibAt P.k P.r z z' π π' g, CapEig P π' Fr ρ E ∧ E ≠ 0
def KLIsoAlg : Prop :=
  ∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V'] (n : ℕ) (E : Fin n → Fin n → Module.End ℂ V) (E' : Fin n → Fin n → Module.End ℂ V')
    (m : Fin n → ℂ), GlRel E → GlRel E' → Qr.Irr E → Qr.Irr E' → Qr.SDec m →
    (∀ (w : ℂ) (v : V), qdet E w v = Qr.cpol m w • v) → (∀ (w : ℂ) (v : V'), qdet E' w v = Qr.cpol m w • v) →
    ∃ A : V' →ₗ[ℂ] V, A ≠ 0 ∧ ∀ a b, A ∘ₗ E' a b = E a b ∘ₗ A
def KLLieGrp : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
    [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ)
    (π : Q.Mx k r → (Wp →L[ℂ] Wp)) (π' : Q.Mx k r → (Wq →L[ℂ] Wq)),
    inWb k r z → inWb k r z' → 0 < Tz k r z → 0 < Tz k r z' → Qr.IsRepW k r z π → Qr.IsRepW k r z' π' →
    ∀ g : Q.Mx k r, g ∈ Q.Glev k r (Fin.last r) → Q.GGl k r z z' g ≠ 0 →
    ∀ Fr : Fin (k - 1) → Fin (2 * r + k + 1) → ℂ, Q.IsFrameOf k r [g⁻¹ *ᵥ z, z'] Fr →
    ∀ A : Wq →L[ℂ] Wp, (∀ (a b : Fin (k - 1)) (v : Wq), A (Qr.EB π' Fr a b v) = Qr.EB π (fun i => g *ᵥ Fr i) a b (A v)) →
      A ∈ FibAt k r z z' π π' g
def KLExistsOf : Prop := KLIsoAlg → KLLieGrp → KLExists
def GTKLineOfCut : Prop := KLEig → KLAtMost → KLExists → GTKLine
section asm
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
end asm
section hs
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end hs
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


