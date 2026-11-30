-- Prove2me | Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:08:27.087096+00:00
-- url     : https://prove2.me/theorems/e294635e-4ef6-4016-9766-d4689a280d22
-- title:
--   Support G
-- statement:
--   Definitions and structural lemmas for Support G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean

import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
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
namespace Formalism.L2.SG.SupportG
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Abstract
end Abstract
variable {D : Formalism.BasicNotions.D7}
def normG (T T' : ℕ) (w : Point D.host.E (D.R.rS + 1)) : ℚ := |Algebra.norm ℚ (Gpt T T' w)|
def SupportLoc (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (p : PlF D), Agree δ M p →
  ∀ (T T' : ℕ) (w w' : Point D.host.E (D.R.rS + 1)), kind w = kind w' → KtopP M δ T T' p w w' ≠ 0 →
    (M p).modK ((D.s.atP p).ιE (Dmin w (D.R.rS + 1))) = (M p).modK ((D.s.atP p).ιE (Dmin w' (D.R.rS + 1))) ∧
    (M p).modK ((D.s.atP p).ιE (Dmin w D.R.rS)) = (M p).modK ((D.s.atP p).ιE (Dmin w' D.R.rS))
def SupportLemma (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) →
  ∀ (T T' : ℕ) (w w' : Point D.host.E (D.R.rS + 1)),
    (Function.mulSupport fun p => KtopP M δ T T' p w w').Finite →
    KtopG M δ T T' w w' ≠ 0 → normG T T' w = normG T T' w'
def SupportVec (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) →
  ∀ (T T' : ℕ) (w w' : Point D.host.E (D.R.rS + 1)) (κ : Option D.host.E)
    (th : ∀ p, Option ((M p).Cls D.R.rS)),
    (Function.mulSupport fun p => BBtop M δ T T' p w (th p)).Finite →
    (Function.mulSupport fun p => BBtop M δ T T' p w' (th p)).Finite →
    BBG M δ T T' w κ th ≠ 0 → BBG M δ T T' w' κ th ≠ 0 → normG T T' w = normG T T' w'
def NormProd (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ x : D.host.E, x ≠ 0 →
      ∏ᶠ p, (M p).modK ((D.s.atP p).ιE x) = (((|Algebra.norm ℚ x| : ℚ)) : ℝ)⁻¹
def PartnerSum {Y : TermTie D} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {u u' : D.what₂.Word} (X : TermLoc D Y δ M u u') : Prop :=
  ∀ γ : D.s.Term u u', D.s.generic γ → Gpt (D.mem u).A.T (D.mem u').A.T (D.s.ptOf γ) ≠ 0 →
  ∀ w' : Point D.host.E (D.R.rS + 1), Gpt (D.mem u).A.T (D.mem u').A.T w' ≠ 0 →
    HasSum (fun P : {P : D.s.Pair u u' // Formalism.MainNotions.S.scalarP D.s P ∧ D.s.pfst P = γ ∧ D.s.ptOf (D.s.psnd P) = w'} =>
        star (D.s.cTerm (D.s.psnd P.1)))
      (star (BBG M δ (D.mem u).A.T (D.mem u').A.T w' (kind (D.s.ptOf γ)) (thCls X γ)))
def SupportUnderDensityBound (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    {Y : TermTie D} (X : ∀ u u' : D.what₂.Word, TermLoc D Y δ M u u') (cN : D.what₂.Word → D.what₂.Word → ℝ) : Prop :=
  (∀ p, Agree δ M p) →
  ∀ u u' : D.what₂.Word, (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2] →
  Formalism.MainNotions.LocalBesselAndTopKernel.GLOB.CNT (X u u') (cN u u') → PartnerSum (X u u') →
  ∀ ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp], (∀ p, Irreducible (ϖ p)) →
  ∀ Dsup : ℝ, 0 ≤ Dsup →
    (∀ γ : D.s.Term u u', D.s.generic γ → Gpt (D.mem u).A.T (D.mem u').A.T (D.s.ptOf γ) ≠ 0 →
      densT (X u u') ϖ γ ≤ Dsup) →
    ∀ (ι : Type) [Fintype ι] (w : ι → Point D.host.E (D.R.rS + 1)),
      (∀ x, Gpt (D.mem u).A.T (D.mem u').A.T (w x) ≠ 0) →
      ((Dsup : ℂ) • (Matrix.of fun x y => KtopG M δ (D.mem u).A.T (D.mem u').A.T (w x) (w y)) -
        Matrix.of fun x y => Formalism.MainNotions.S.Kgs D.s u u' (w x) (w y) /
          ((Real.sqrt (n0 (cN u u') (D.mem u).A.T (D.mem u').A.T (w x) *
            n0 (cN u u') (D.mem u).A.T (D.mem u').A.T (w y)) : ℝ) : ℂ)).PosSemidef
def SupportUnderDensityBoundAllModels (D : Formalism.BasicNotions.D7) {Y : TermTie D} (Z : TermLocs D Y) (cN : D.what₂.Word → D.what₂.Word → ℝ) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p), SupportUnderDensityBound δ M (fun u u' => Z δ M hA u u') cN
end Formalism.L2.SG.SupportG


