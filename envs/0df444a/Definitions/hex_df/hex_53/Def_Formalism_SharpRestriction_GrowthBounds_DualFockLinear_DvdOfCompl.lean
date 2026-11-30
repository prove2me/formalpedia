-- Prove2me | Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:01:58.608121+00:00
-- url     : https://prove2.me/theorems/df53ff11-ca7e-57eb-8cad-ba3dbd7b9c34
-- title:
--   Dvd Of Compl
-- statement:
--   Definitions and structural lemmas for Dvd Of Compl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DvdOfCompl.lean

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model (Nv)
def TransStep : Prop :=
  ∀ (p n' : ℕ) [Fact p.Prime] (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O) (hS : HidaSetting p n' W Qq O Kf ι σ j w)
    (φ : WF p n' ≃+* W), IsWittIdent σ φ → ∀ (m r : ℕ), 2 ≤ m → 1 ≤ r → r < m + 1 →
  ∀ (d : Fin n' → ℕ) (rest lam0 : Fin n' → Fin (m + 1) → ℤ), lam0 = flW d + rest → IsDominant rest →
  ∀ (e : Edge W Qq (m + 1)), IsEdge p n' r e →
  ∀ (hm : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')),
    IsUnit hm.det → IsGLW g → IsEdgeBasis p r e (hm * ((matQ φ g)⁻¹).transpose) →
  letI : Algebra (WF p n') O := algOfIdent j φ
  ∀ Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d)),
    IsTrueTheta hS d (flW d) (vecE n') hm Θ →
  ∀ (I : Type) [Fintype I] (sO : I → MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) O),
    (∀ i, sO i ∈ tensorLat O O (fun s => dualWeyl O (m + 1) (m + 1) (nuOf (lamAt rest s)))) →
    ∃ sh : I → Vsp Kf rest, (∀ i, sh i ∈ Re p ι σ w r rest e) ∧
      ∀ (P : I → ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O))
        (Q : I → MvPolynomial (Fin n' × Fin (m + 1)) O),
        (∀ i, subst p n' O w n' r g (P i : MvPolynomial (TV n' (m + 1)) (KK O)) = map (algebraMap O (KK O)) (Q i)) →
        ∀ v : Vsp Kf lam0,
          ((v : Vsp Kf lam0) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) =
            ∑ i, ((Θ (P i) : Vsp Kf (flW (m := m) d)) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) *
              ((sh i : Vsp Kf rest) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) →
          v ∈ scale (algebraMap O Kf w ^ (1 : ℤ)) (Re p ι σ w r lam0 e) →
          ∃ R : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) O,
            ∑ i, thAll O n' m (vecE n') (Q i) * sO i = C w * R
def SPStep (C : ℝ) : Prop :=
  ∀ (p : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
    (n' m r : ℕ) [Fact p.Prime] [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de h x : ℝ)
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (aT bT : Fin n' → ℤ) (a Y : ℝ) (cpp c0 Dp cStar : ℕ),
    UnramifiedQuadraticSetting p n' W Qq O Kf ι σ j w →
    Hyps C p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar →
    ∀ φ : WF p n' ≃+* W, IsWittIdent σ φ →
    ∀ (hrk : r ≤ m + 1),
    ∀ F : Frames n' r, FramesOK TT L₁ L₂ (orbitWindowCount r de h x) (goodG' r de h x) F →
    ∀ (g : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')), IsGLW g →
    letI : Algebra (WF p n') O := algOfIdent j φ
    ∀ c' Q : ℕ, ∃ SPO : MvPolynomial (TV n' (m + 1)) O,
      subst p n' O w n' r g (SPtrue p n' O F hrk g c' Q) = map (algebraMap O (KK O)) SPO ∧
        map (IsLocalRing.residue O) SPO ≠ 0
def SubstPol : Prop :=
  ∀ (p n' : ℕ) [Fact p.Prime] (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O), HidaSetting p n' W Qq O Kf ι σ j w →
    ∀ (φ : WF p n' ≃+* W), IsWittIdent σ φ → ∀ (k r : ℕ) (d : Fin n' → ℕ) (g : Matrix (Fin k) (Fin k) (WF p n')), IsGLW g →
    letI : Algebra (WF p n') O := algOfIdent j φ
    ∀ F ∈ Pol (KK O) (ι := Fin n') k d, subst p n' O w n' r g F ∈ Pol (KK O) (ι := Fin n') k d
end Formalism.MainNotions.TestSideCounting


