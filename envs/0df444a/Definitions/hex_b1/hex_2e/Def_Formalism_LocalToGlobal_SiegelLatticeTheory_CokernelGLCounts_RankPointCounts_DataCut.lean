-- Prove2me | Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:01:56.168077+00:00
-- url     : https://prove2.me/theorems/b12e927e-4573-59c5-8f12-b89dbbed7346
-- title:
--   Data Cut
-- statement:
--   Definitions and structural lemmas for Data Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DataCut.lean

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_96.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensitySumsAndDomination
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_93.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFilterResCharLe
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.DataCut
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open scoped ComplexOrder
def PtUnitAE (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (T T' n : ℕ) (w : Point D.host.E n), n ≤ D.R.rS + 1 →
    {p : PlF D | ¬ ((M p).split = none ∧ (∀ x ∈ (M p).R, (M p).psiR x = 1) ∧
      ∃ a, modPt δ T T' p w = some a ∧ (M p).InGLR a)}.Finite
def qP {D : Formalism.BasicNotions.D7} (p : PlF D) : ℝ :=
  (Nat.card (IsLocalRing.ResidueField 𝒪[(D.s.atP p).Fp]) : ℝ)
def DensLocBound (D : Formalism.BasicNotions.D7) : Prop :=
  2 * D.R.rS + 2 + D.R.f + 5 ≤ D.R.k →
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (L : CntLocal.LocSp D M) (u u' : D.what₂.Word),
    (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Formalism.MainNotions.S.Lat.gS D) ^ 2] →
    ∀ (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
      (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)), IsRowReps D F0 what₂ →
    ∀ ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp], (∀ p, Irreducible (ϖ p)) →
    ∀ Z : CntLocal.MatZ D, (∃ Λ ∈ what₂, (CntLocal.EZ (CntLocal.Tn u') F0 Λ Z).Nonempty) →
      (∀ p, 0 < CntLocal.densP L δ ϖ (CntLocal.Tn u) (CntLocal.Tn u') Z p ∧
        CntLocal.densP L δ ϖ (CntLocal.Tn u) (CntLocal.Tn u') Z p / alpD u u' p ≤
          Real.exp (4 * (qP p ^ (D.R.k - 2 * D.R.rS - 2))⁻¹)) ∧
      {p | CntLocal.densP L δ ϖ (CntLocal.Tn u) (CntLocal.Tn u') Z p / alpD u u' p <
          Real.exp (-(5 * (qP p ^ (D.R.k - 2 * D.R.rS - 2))⁻¹))}.Finite
def AlpBound (D : Formalism.BasicNotions.D7) : Prop :=
  2 * D.R.rS + 2 + D.R.f + 5 ≤ D.R.k → ∀ (u u' : D.what₂.Word) (p : PlF D),
    Real.exp (-(2 * (qP p ^ (D.R.k - 2 * D.R.rS - 2))⁻¹)) ≤ alpD u u' p ∧
      alpD u u' p ≤ Real.exp (2 * (qP p ^ (D.R.k - 2 * D.R.rS - 2))⁻¹)
def PlacesOver (D : Formalism.BasicNotions.D7) : Prop :=
  (∀ p : PlF D, ((Loc.resChar p : ℕ) : ℝ) ≤ qP p) ∧
  ∀ (m : ℕ) (S : Finset (PlF D)), (∀ p ∈ S, Loc.resChar p = m) → S.card ≤ D.R.f
section Rows
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def rowKer (vR : TermDef.Term D u u' F0 what₂ → ℝ) (κ : TermDef.Term D u u' F0 what₂ → ℕ) (nc : ℝ)
    (x y : TB.Pt D.host.E) : ℂ :=
  ∑' ρ : ℕ, rowVec vR κ nc ρ x * (starRingEnd ℂ) (rowVec vR κ nc ρ y)
end Rows
def RowsFinAt (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (u u' : D.what₂.Word),
    (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Formalism.MainNotions.S.Lat.gS D) ^ 2] →
    ∀ (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)),
      IsRowReps D F0 what₂ →
    ∀ (nc : ℝ) (κ : TermDef.Term D u u' F0 what₂ → ℕ), RowLabel κ → ∀ x : TB.Pt D.host.E,
      {ρ : ℕ | rowVec (PairVal.vRdef D u u' F0 what₂ δ M) κ nc ρ x ≠ 0}.Finite
def RowsDomAt (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (Wp Wq : InfinitePlace D.host.E → Type) [∀ x, NormedAddCommGroup (Wp x)]
    [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] (S : C.HidaSetting D.host.E Wp Wq) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep), (∀ p, Agree δ M p) →
    ∀ (L : CntLocal.LocSp D M) (u u' : D.what₂.Word),
    (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Formalism.MainNotions.S.Lat.gS D) ^ 2] → Compat S u u' →
    ∀ (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)),
      IsRowReps D F0 what₂ →
    ∀ ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp], (∀ p, Irreducible (ϖ p)) →
    ∀ nc : ℝ, CntLocal.Formula δ L u u' F0 what₂ nc → ∀ α : ℝ, 0 < α →
    BddAbove (densSet L δ ϖ u u' F0 what₂) →
    ∀ κ : TermDef.Term D u u' F0 what₂ → ℕ, RowLabel κ →
    ∀ Y : Finset (TB.Pt D.host.E), (∀ p ∈ Y, TB.IsPt p ((dOf S δ M u u').r + 1)) →
      TB.PSDOn Y (fun p q => ((supDens L δ ϖ u u' F0 what₂ / α : ℝ) : ℂ) *
          (dOf S δ M u u').Kr ((dOf S δ M u u').r + 1) p q -
        rowKer (PairVal.vRdef D u u' F0 what₂ δ M) κ (nc * α) p q)
def ClK {E W : Type} [Field E] (Dt : TB.Data E W) : Prop :=
  ∀ (i : ℕ) (Y : Finset (TB.Pt E)),
    ∃ (P : Type) (_ : Fintype P) (pl : P → PB.Place E) (η : ∀ p, TB.Pt E → A5.Point (pl p).K)
      (cl : P → TB.Pt E → Option E) (d : P → TB.Pt E → ℂ) (a : TB.Pt E → ℝ),
      ∀ x ∈ Y, ∀ y ∈ Y, Dt.Kr i x y = (a x : ℂ) * a y *
        ∏ p, if cl p x = cl p y then
          d p x * (starRingEnd ℂ) (d p y) * A5.Kp (pl p).R (pl p).ψ (η p x) (η p y) else 0
def ClS {E W : Type} [Field E] (Dt : TB.Data E W) : Prop :=
  ∀ i s, 1 ≤ s → s ≤ i → i ≤ Dt.r + 1 → ∀ Y : Finset (TB.Pt E), (∀ h ∈ Y, TB.level h = i - s) →
    ∃ (P : Type) (_ : Fintype P) (S : P → J.LocSys E (TB.Pt E)) (a : TB.Pt E → ℝ),
      (∀ p, ((i = Dt.r + 1 ∧ s = 1) ∧ PB.IsTopSys (S p) Y false) ∨
        (¬ (i = Dt.r + 1 ∧ s = 1) ∧ PB.IsPull (S p) Y s false) ∨ PB.IsOut (S p) Y s (i = Dt.r + 1 ∧ s = 1)) ∧
      (∀ t t', t ≠ 0 → t' ≠ 0 → ∀ h ∈ Y, ∀ h' ∈ Y,
        (J.sysOf Dt i s).N t t' h h' = (J.scaleSys a (J.prodSys S)).N t t' h h') ∧
      (∀ h ∈ Y, ∀ h' ∈ Y, (J.sysOf Dt i s).B h h' = (J.scaleSys a (J.prodSys S)).B h h') ∧
      (J.sysOf Dt i s).L = ⨅ p, (S p).L ∧ (⨅ p, (S p).L') ≤ (J.sysOf Dt i s).L'
def ClT {E W : Type} [Field E] (Dt : TB.Data E W) : Prop :=
  ∀ (h h' : TB.Pt E) (t t' : E), TB.level h = Dt.r → TB.level h' = Dt.r → t ≠ 0 → t' ≠ 0 → t ≠ t' →
    Dt.Kr (Dt.r + 1) (TB.join h 1 t) (TB.join h' 1 t') = 0
def LMAt (D : Formalism.BasicNotions.D7) (P : ∀ {W : Type}, TB.Data D.host.E W → Prop) : Prop :=
  ∀ (Wp Wq : InfinitePlace D.host.E → Type) [∀ x, NormedAddCommGroup (Wp x)]
    [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] (S : C.HidaSetting D.host.E Wp Wq) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep), (∀ p, Agree δ M p) →
    ∀ u u' : D.what₂.Word, Compat S u u' → P (dOf S δ M u u')
def LocalModelK (D : Formalism.BasicNotions.D7) : Prop := LMAt D ClK
def LocalModelS (D : Formalism.BasicNotions.D7) : Prop := LMAt D ClS
def LocalModelT (D : Formalism.BasicNotions.D7) : Prop := LMAt D ClT
section KrF
variable {D : Formalism.BasicNotions.D7}
def badSet (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (T T' n : ℕ) (w : Point D.host.E n) : Set (PlF D) :=
  {p : PlF D | ¬ ((M p).split = none ∧ (∀ x ∈ (M p).R, (M p).psiR x = 1) ∧
      ∃ a, modPt δ T T' p w = some a ∧ (M p).InGLR a)}
end KrF
section DensA
variable {D : Formalism.BasicNotions.D7}
end DensA
section Label
variable {D : Formalism.BasicNotions.D7}
instance countable_E : Countable D.host.E :=
  (Module.finBasis ℚ D.host.E).equivFun.injective.countable
instance countable_V : Countable (VS D).V :=
  (VS D).frame.equivFun.injective.countable
end Label
section RowsA
variable {D : Formalism.BasicNotions.D7}
end RowsA
section LMT
end LMT
section RowsFin
variable {D : Formalism.BasicNotions.D7}
end RowsFin
section Places
def ResCardD (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ p : PlF D, Nat.card (IsLocalRing.ResidueField 𝒪[(D.s.atP p).Fp]) = p.asIdeal.absNorm
end Places
def TopUnram (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ T T' : ℕ, ∃ θ0 : ∀ p, Option ((M p).Cls D.R.rS),
      ∀ w : Point D.host.E (D.R.rS + 1),
        (∃ S : Finset (PlF D), Formalism.L2.SG.Pf.UnramOff M δ T T' θ0 S w) ∧ ∀ p, Formalism.L2.SG.Pf.BBsq M δ T T' p w
section RD
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def EligAt (t : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)) : Prop := Elig t ∧ t.atPt w
def PartnerSumC (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (vR : TermDef.Term D u u' F0 what₂ → ℝ) (th : TermDef.Term D u u' F0 what₂ → ∀ p, Option ((M p).Cls D.R.rS)) :
    Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w →
  ∀ w' : Point D.host.E (D.R.rS + 1), Gpt (D.mem u).A.T (D.mem u').A.T w' ≠ 0 →
    HasSum (fun γ' : {γ' : TermDef.Term D u u' F0 what₂ // Corank.TermScal D γ γ' ∧ EligAt γ' w'} =>
        PairVal.cAt vR γ'.1 w')
      (BBG M δ (D.mem u).A.T (D.mem u').A.T w' (kind w) (th γ))
def FiberCntC (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (vR : TermDef.Term D u u' F0 what₂ → ℝ) (nc : ℝ)
    (th : TermDef.Term D u u' F0 what₂ → ∀ p, Option ((M p).Cls D.R.rS)) (dn : TermDef.Term D u u' F0 what₂ → ℝ) :
    Prop :=
  ∀ w : Point D.host.E (D.R.rS + 1), Gpt (D.mem u).A.T (D.mem u').A.T w ≠ 0 →
  ∀ (γ₀ : TermDef.Term D u u' F0 what₂) (w₀ : Point D.host.E (D.R.rS + 1)), EligAt γ₀ w₀ →
    HasSum (fun γ : {γ : TermDef.Term D u u' F0 what₂ // EligAt γ w ∧ kind w = kind w₀ ∧ th γ = th γ₀} =>
        (PairVal.massTerm γ.1 : ℂ) * PairVal.cAt vR γ.1 w)
      ((n0 nc (D.mem u).A.T (D.mem u').A.T w : ℂ) * (dn γ₀ : ℂ) *
        (((Formalism.L2.SG.Pf.autR M (th γ₀))⁻¹ : ℝ) : ℂ) * BBG M δ (D.mem u).A.T (D.mem u').A.T w (kind w₀) (th γ₀))
end RD
def RowsDatum (D : Formalism.BasicNotions.D7) : Prop :=
  (VS D).SigOK →
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (L : CntLocal.LocSp D M) (u u' : D.what₂.Word),
    (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Formalism.MainNotions.S.Lat.gS D) ^ 2] →
    ∀ (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)),
      IsRowReps D F0 what₂ →
    ∀ ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp], (∀ p, Irreducible (ϖ p)) →
    ∀ nc : ℝ, CntLocal.Formula δ L u u' F0 what₂ nc →
      (∀ d ∈ densSet L δ ϖ u u' F0 what₂, 0 ≤ d) ∧
      ∃ (th : TermDef.Term D u u' F0 what₂ → ∀ p, Option ((M p).Cls D.R.rS)) (dn : TermDef.Term D u u' F0 what₂ → ℝ),
        (∀ θ0 : ∀ p, Option ((M p).Cls D.R.rS),
          (∀ w, ∃ S : Finset (PlF D), Formalism.L2.SG.Pf.UnramOff M δ (D.mem u).A.T (D.mem u').A.T θ0 S w) →
          ∀ γ w, EligAt γ w → Formalism.L2.SG.Pf.Restricted θ0 (th γ)) ∧
        (∀ γ w, EligAt γ w → dn γ ∈ densSet L δ ϖ u u' F0 what₂) ∧
        PartnerSumC δ M (PairVal.vRdef D u u' F0 what₂ δ M) th ∧
        FiberCntC δ M (PairVal.vRdef D u u' F0 what₂ δ M) nc th dn
section RDProof
end RDProof
section RDProof2
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def chat (vR : TermDef.Term D u u' F0 what₂ → ℝ) (κ : TermDef.Term D u u' F0 what₂ → ℕ) (nc : ℝ) (ρ : ℕ)
    (w : Point D.host.E (D.R.rS + 1)) : ℂ :=
  (∑' t : {t : TermDef.Term D u u' F0 what₂ // Elig t ∧ κ t = ρ ∧ t.atPt w},
      ((Real.sqrt (PairVal.massTerm t.1) : ℝ) : ℂ) * PairVal.cAt vR t.1 w) /
    ((Real.sqrt (n0 nc (D.mem u).A.T (D.mem u').A.T w) : ℝ) : ℂ)
end RDProof2
section RDProof3
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end RDProof3
section RDProof4
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end RDProof4
section RDProof5
variable {D : Formalism.BasicNotions.D7}
end RDProof5
section Close
end Close
end Formalism.L2.SG.DataCut


