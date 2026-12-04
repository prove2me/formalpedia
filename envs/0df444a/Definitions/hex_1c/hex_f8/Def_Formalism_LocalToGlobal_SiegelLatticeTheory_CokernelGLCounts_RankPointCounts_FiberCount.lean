-- Prove2me | Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T04:36:45.430091+00:00
-- url     : https://prove2.me/theorems/1cf8e75c-8dc9-52c2-a7c5-cea482abbf79
-- title:
--   Fiber Count
-- statement:
--   Definitions and structural lemmas for Fiber Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FiberCount.lean

import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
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
namespace Formalism.L2.SG.Pf.FCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.PCount
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Steps
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (L : CntLocal.LocSp D M) (u u' : D.what₂.Word)
  (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
def thZ (w : Point D.host.E (D.R.rS + 1)) (Z : PairVal.MatR D) (p : PlF D) : Option ((M p).Cls D.R.rS) :=
  thL M δ (D.mem u).A.T (D.mem u').A.T p w (CntLocal.ZZP (M := M) δ u u' p Z)
def ThOfTup : Prop :=
  PairVal.NormRepExists D u u' F0 what₂ → IsRowReps D F0 what₂ → EligRel u u' F0 what₂ →
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w →
  ∀ Z : PairVal.MatR D, AtMat w Z → locT M δ γ = tupZ M δ u u' Z → thT M δ γ = thZ M δ u u' w Z
def ThOfCls : Prop :=
  ∀ (w : Point D.host.E (D.R.rS + 1)) (Z : PairVal.MatR D), AtMat w Z → ∀ p,
    IsLCls M δ (D.mem u).A.T (D.mem u').A.T p w (tupZ M δ u u' Z p) →
    thL M δ (D.mem u).A.T (D.mem u').A.T p w (repL M δ (D.mem u).A.T (D.mem u').A.T p w (tupZ M δ u u' Z p)) =
      thZ M δ u u' w Z p
def FibSum : Prop :=
  (∀ p, Agree δ M p) → (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2] → PrimeHyp D u (Tu D u') →
  PairVal.NormRepExists D u u' F0 what₂ → IsRowReps D F0 what₂ → EligRel u u' F0 what₂ →
  ∀ w : Point D.host.E (D.R.rS + 1), Gpt (D.mem u).A.T (D.mem u').A.T w ≠ 0 →
  ∀ Z : PairVal.MatR D, AtMat w Z → (∀ Λ ∈ what₂, CntLocal.cntE (CntLocal.Tn u') F0 Λ Z ≠ ⊤) →
    HasSum (fun γ : {γ : TermDef.Term D u u' F0 what₂ // EligAt γ w ∧ locT M δ γ = tupZ M δ u u' Z} =>
        (PairVal.massTerm γ.1 : ℂ) * ((PairVal.orbT D u u' F0 what₂ γ.1 (zT γ.1)).ncard : ℂ))
      (CntLocal.nu (CntLocal.Tn u') F0 what₂ Z : ℂ)
def NuNotCls : Prop :=
  (∀ p, Agree δ M p) → (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2] → PrimeHyp D u (Tu D u') → IsRowReps D F0 what₂ →
  ∀ (w : Point D.host.E (D.R.rS + 1)) (Z : PairVal.MatR D), AtMat w Z →
    (∃ p, ¬ IsLCls M δ (D.mem u).A.T (D.mem u').A.T p w (tupZ M δ u u' Z p)) →
    CntLocal.nu (CntLocal.Tn u') F0 what₂ Z = 0
def DensTh : Prop :=
  (∀ p, Agree δ M p) → (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2] → PrimeHyp D u (Tu D u') →
  ∀ (ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp]), (∀ p, Irreducible (ϖ p)) →
  ∀ (w w' : Point D.host.E (D.R.rS + 1)) (Z Z' : PairVal.MatR D), kind w = kind w' → AtMat w Z → AtMat w' Z' →
  ∀ p, thZ M δ u u' w Z p ≠ none → thZ M δ u u' w Z p = thZ M δ u u' w' Z' p →
    CntLocal.densP L δ ϖ (CntLocal.Tn u) (CntLocal.Tn u') Z p =
      CntLocal.densP L δ ϖ (CntLocal.Tn u) (CntLocal.Tn u') Z' p
def GOfMat : Prop :=
  ∀ (w : Point D.host.E (D.R.rS + 1)) (Z : PairVal.MatR D), AtMat w Z →
    CntLocal.GZ (CntLocal.Tn u) (CntLocal.Tn u') Z = Gpt (D.mem u).A.T (D.mem u').A.T w
def EligPos : Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w →
    TotPos (Gpt (D.mem u).A.T (D.mem u').A.T w)
end Steps
section SlopeTestRemainingChoices
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end SlopeTestRemainingChoices
section Assembly
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp} {L : CntLocal.LocSp D M} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end Assembly
section GMat
variable {D : Formalism.BasicNotions.D7}
end GMat
end Formalism.L2.SG.Pf.FCount


