-- Prove2me | Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:04:58.16365+00:00
-- url     : https://prove2.me/theorems/f48b0bc5-3dbf-5e60-83bb-f3b69376010e
-- title:
--   Double Coset Single Unfolding
-- statement:
--   Definitions and structural lemmas for Double Coset Single Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DoubleCosetSingleUnfolding.lean

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_3d.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldUnfold
import Definitions.hex_3b.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldDCUnfold
import Definitions.hex_fa.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ComplexDoubleCosets_ComplexDoubleCoset
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_92.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinal
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
namespace Formalism.L2.SG.Pf.Slab
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
section DC
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
end DC
section Tiling
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
end Tiling
section SlabProps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂)
def SlabCover (Ωs : cs.Cl → Set X.B.I.Ginf) : Prop :=
  (∀ y : X.B.I.GA, (∃ n h k, IsDec X u y.2 n h k) → ∃ s ∈ Srat X u, ∃ ρ, s * y ∈ slab cs ρ (Ωs ρ)) ∧
    ∀ (ρ ρ' : cs.Cl) (y : X.B.I.GA) (s : X.B.I.GA), s ∈ Srat X u →
      y ∈ slab cs ρ (Ωs ρ) → s * y ∈ slab cs ρ' (Ωs ρ') → s = 1 ∧ ρ = ρ'
end SlabProps
section SlabClosed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
def SlabCoverC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u : D.what₂.Word)
    (Ωs : (Y.cs u).Cl → Set X.B.I.Ginf),
    X.LevelSubgroupNormalized → Formalism.L2.SG.PoincareInHH.Cut.NeatKu X u Y.hK →
    (∀ ρ, Formalism.L2.SG.HidaSetting.IsSFund X.B.I (NOcol (X.Fu u) (Y.cs u) ρ) (Ωs ρ)) →
    SlabCover (Y.cs u) Ωs
def RegroupC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    X.LevelSubgroupNormalized →
    Formalism.L2.SG.WuDecay.FoldOK X u Y.hK → Formalism.L2.SG.WuDecay.FoldOK X u' Y.hK →
    InHH X u Y.hK → InHH X u' Y.hK →
    FundExists X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') →
    OOIntAll X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') →
    OOFundIndep X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') →
    AmpWellDef (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u') →
    AbsConvT (X.Fu u) (X.Fu u') Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') →
    Regroup (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') Y.hK (Y.Dt u')
end SlabClosed
section SlabFDPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂)
end SlabFDPf
section OOSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (X u u' F0 F0' what₂ rows') in

def OOLintSum : Prop :=
  ∑' t : GTerm X u u' F0 F0' what₂ rows',
    ∫⁻ x in FundOf t, ‖X.Wu u x‖ₑ * ‖X.Wu u' (t.pt.1⁻¹ * x)‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) < ⊤
end OOSum
section DT
end DT
end Formalism.L2.SG.Pf.Slab
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
  Formalism.L2.SG.Pf.Slab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def OOLintSumC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    Formalism.L2.SG.WuDecay.FoldOK X u Y.hK → Formalism.L2.SG.WuDecay.FoldOK X u' Y.hK →
    FundExists X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') →
    OOLintSum X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.Slab
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
section TilingE
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
end TilingE
section SlabE
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂)
end SlabE
end Formalism.L2.SG.Pf.Slab
namespace Formalism.L2.SG.Pf.Slab
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
section TermsLE
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
def TermsLE {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (cs : ColSys X u what₂)
    (rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (hK : X.LevelSubgroupCharacter) (Dt' : Set X.B.I.GA)
    (Ωs : cs.Cl → Set X.B.I.Ginf) : Prop :=
  ∃ (n n' : ℕ) (T : Fin n → Cu X u hK) (T' : Fin n' → Cu X u' hK) (C : ℝ≥0∞), C ≠ ⊤ ∧
    ∀ Λ ∈ what₂,
      ∑' t : {t : GTerm X u u' F0 F0' what₂ rows' // t.lam = Λ},
          ∫⁻ x in FundOf t.1, ‖X.Wu u x‖ₑ * ‖X.Wu u' (t.1.pt.1⁻¹ * x)‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) ≤
        C * ∑ i, ∑ j, ∫⁻ y in Ωs (cs.base Λ),
          ‖Ph X u hK (T i) (y, (cs.h (cs.base Λ) : X.B.I.Gf) * X.xu u)‖ₑ *
            ∑' δ : Dt', ‖Ph X u' hK (T' j) ((δ : X.B.I.GA) * (y, (cs.h (cs.base Λ) : X.B.I.Gf) * X.xu u))‖ₑ
          ∂(Formalism.L2.SG.ProjRows.muInf X.B.I)
def TermsLEC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
    (Ωs : (Y.cs u).Cl → Set X.B.I.Ginf),
    (∀ ρ, Formalism.L2.SG.HidaSetting.IsSFund X.B.I (NOcol (X.Fu u) (Y.cs u) ρ) (Ωs ρ)) →
    Formalism.L2.SG.WuDecay.FoldOK X u Y.hK → Formalism.L2.SG.WuDecay.FoldOK X u' Y.hK →
    TermsLE X u u' (X.Fu u) (X.Fu u') (Y.cs u) (Y.what₂ u') Y.hK (Y.Dt u') Ωs
end TermsLE
end Formalism.L2.SG.Pf.Slab
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
  Formalism.L2.SG.Pf.Slab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.Slab
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
section Split
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
def aB {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (Y : Full X) (u : D.what₂.Word)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) : X.B.I.Gf :=
  ((Y.cs u).h ((Y.cs u).base Λ) : X.B.I.Gf) * X.xu u
abbrev NOlam {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V) :
    Subgroup X.B.I.Ginf :=
  ROsub X (X.Fu u) (X.Fu u) Λ Λ 1
def MajPtC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    ∃ (n n' : ℕ) (T : Fin n → Cu X u Y.hK) (T' : Fin n' → Cu X u' Y.hK) (c : ℝ≥0∞), c ≠ ⊤ ∧
      ∀ (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) (x : X.B.I.Ginf),
        ‖X.Wu u x‖ₑ * ‖X.Wu u' (t.pt.1⁻¹ * x)‖ₑ ≤
          c * ∑ i, ∑ j, ‖Ph X u Y.hK (T i) (x, aB Y u t.lam)‖ₑ *
            ‖Ph X u' Y.hK (T' j) (t.pt⁻¹ * (x, aB Y u t.lam))‖ₑ
def RInvC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
    (T : Cu X u Y.hK) (T' : Cu X u' Y.hK) (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')),
    ∀ r ∈ ROinf t, ∀ x : X.B.I.Ginf,
      ‖Ph X u Y.hK T (r * x, aB Y u t.lam)‖ₑ * ‖Ph X u' Y.hK T' (t.pt⁻¹ * (r * x, aB Y u t.lam))‖ₑ =
        ‖Ph X u Y.hK T (x, aB Y u t.lam)‖ₑ * ‖Ph X u' Y.hK T' (t.pt⁻¹ * (x, aB Y u t.lam))‖ₑ
def CountC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
      ∀ (T : Cu X u Y.hK) (T' : Cu X u' Y.hK) (Λ : Submodule (𝓞 D.host.E) (VS D).V), Λ ∈ Y.what₂ u →
      ∀ (E : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') → Set X.B.I.Ginf),
        (∀ t, t.lam = Λ → IsRightTransversal (NOlam X u Λ) (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin) (E t)) →
        ∀ x : X.B.I.Ginf,
          ∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ}, ∑' m : E t.1,
              ‖Ph X u Y.hK T ((m : X.B.I.Ginf) * x, aB Y u Λ)‖ₑ *
                ‖Ph X u' Y.hK T' (t.1.pt⁻¹ * ((m : X.B.I.Ginf) * x, aB Y u Λ))‖ₑ ≤
            M * (‖Ph X u Y.hK T (x, aB Y u Λ)‖ₑ *
              ∑' δ : Y.Dt u', ‖Ph X u' Y.hK T' ((δ : X.B.I.GA) * (x, aB Y u Λ))‖ₑ)
end Split
end Formalism.L2.SG.Pf.Slab
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
  Formalism.L2.SG.Pf.Slab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
  Formalism.L2.SG.Pf.Slab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf


