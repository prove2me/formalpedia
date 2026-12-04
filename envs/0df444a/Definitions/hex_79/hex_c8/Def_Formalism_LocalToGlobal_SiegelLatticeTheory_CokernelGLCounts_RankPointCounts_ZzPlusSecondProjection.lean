-- Prove2me | Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:43.935278+00:00
-- url     : https://prove2.me/theorems/79c8e459-0863-5452-989c-c5877c212921
-- title:
--   Zz Plus Second Projection
-- statement:
--   Definitions and structural lemmas for Zz Plus Second Projection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZzPlusSecondProjection.lean

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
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
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Tau1Cut
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
def ZZOrbT : Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w → ∀ p,
    ∃ l ρ l' ρ' : MatP D p, TieN.IntLow (Zd.M p) l ∧ TieN.IntUp (Zd.M p) ρ ∧ TieN.IntLow (Zd.M p) l' ∧
      TieN.IntUp (Zd.M p) ρ' ∧
      (locH Zd p).ZZplus (tLoc Zd p γ) = l * (CntLocal.ZZP (M := Zd.M) Zd.δ u u' p (zT γ) * LsDatumB.sgnP p) * ρ ∧
      CntLocal.ZZP (M := Zd.M) Zd.δ u u' p (zT γ) * LsDatumB.sgnP p = l' * (locH Zd p).ZZplus (tLoc Zd p γ) * ρ'
def ClsSgn : Prop :=
  ∀ (p : PlF D) (Y : MatP D p) (s : (D.s.atP p).Ep),
    clsOf (Zd.M p) (Y * LsDatumB.sgnP p + cornE p s) = clsOf (Zd.M p) (Y + cornE p s)
variable {Zd u u' F0 what₂}
end Tau1Cut
section SgnCls
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
end SgnCls
section InvR
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E} {n : ℕ}
end InvR
section SplitAlg
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E} {r : ℕ}
end SplitAlg
section VcDef
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def cInv (Zd : LocDat D) (p : PlF D) (k : Fin (D.R.rS + 1)) : (D.s.atP p).Ep :=
  TermLoc.sgnP' D p k * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (yP Zd p ^ (D.R.rS - k.val))
def vc (Zd : LocDat D) (p : PlF D) (γ : TermDef.Term D u u' F0 what₂) : MatP D p :=
  Matrix.of fun k b => (TermLoc.sgnP' D p b * frFac Zd.δ p b) * cInv Zd p k *
    (D.s.atP p).ιE ((((admXi D γ.lam (lf D F0) (repF γ))⁻¹).map (algebraMap (𝓞 D.host.E) D.host.E)) k b)
end VcDef
section VcCut
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
def VolumeConstantAgreement : Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w → ∀ p,
    match (Zd.M p).split with
    | none => ∀ k b, vc Zd p γ k b ∈ (Zd.M p).R
    | some g => ∀ k b, k ≠ b →
        (∃ x ∈ 𝒪[(D.s.atP p).Fp], p1 g.e (vc Zd p γ k b) = (g.q : (D.s.atP p).Fp) * x) ∧
        (∃ x ∈ 𝒪[(D.s.atP p).Fp], p2 g.e (vc Zd p γ k b) = (g.q : (D.s.atP p).Fp) * x)
variable {Zd u u' F0 what₂}
end VcCut
section XiCut
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
def XiTyped : Prop :=
  ∀ (γ : TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1)), EligAt γ w →
    ∀ (p : PlF D) (g : Loc.SplitG (Zd.M p).L), (Zd.M p).split = some g → ∀ k b : Fin (D.R.rS + 1), k < b →
      (∃ x ∈ 𝒪[(D.s.atP p).Fp], p1 g.e ((D.s.atP p).ιE ((((admXi D γ.lam (lf D F0) (repF γ))⁻¹).map
          (algebraMap (𝓞 D.host.E) D.host.E)) k b)) = (g.q : (D.s.atP p).Fp) * x) ∧
      (∃ x ∈ 𝒪[(D.s.atP p).Fp], p2 g.e ((D.s.atP p).ιE ((((admXi D γ.lam (lf D F0) (repF γ))⁻¹).map
          (algebraMap (𝓞 D.host.E) D.host.E)) k b)) = (g.q : (D.s.atP p).Fp) * x)
variable (D) in

def UInt : Prop := ∀ p : PlF D, (D.s.atP p).ιF ((uP p : ℚ) : D.host.F) ∈ 𝒪[(D.s.atP p).Fp]
variable {Zd u u' F0 what₂}
end XiCut
section UIntPf
variable {D : Formalism.BasicNotions.D7}
end UIntPf
end Formalism.L2.SG.Pf.PCount


