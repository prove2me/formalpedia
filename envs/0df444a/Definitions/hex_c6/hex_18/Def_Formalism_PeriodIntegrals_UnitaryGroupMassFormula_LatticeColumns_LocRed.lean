-- Prove2me | Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:39.293598+00:00
-- url     : https://prove2.me/theorems/c618b19c-2454-511c-9ac8-c3f673f93ca6
-- title:
--   Loc Red
-- statement:
--   Definitions and structural lemmas for Loc Red, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/LocRed.lean

import Definitions.hex_ac.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCount
import Definitions.hex_c9.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
variable {D : D7}
def KgH (X : HidaSetting D) (u : D.what₂.Word) (p : TypX X) : Set (KvH X u p.1) :=
  {x | ((x : Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)) : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) ∈
    Kgv X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) (gOf p) p.1}
def HLatGL (X : HidaSetting D) (u : D.what₂.Word) (p : TypX X) : Prop :=
  ∃ ψ : KvH X u p.1 →* GL (Fin D.R.k) (MassDataIdxSteps.Op X p), Function.Surjective ψ ∧
    ∀ x : KvH X u p.1, (∀ i j, ((ψ x : Matrix (Fin D.R.k) (Fin D.R.k) (MassDataIdxSteps.Op X p)) - 1) i j ∈
      Ideal.span {((gOf p : ℕ) : MassDataIdxSteps.Op X p)}) ↔ x ∈ KgH X u p
def HKerIn (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X) : Prop :=
  ∀ x : KvH X u p.1, x ∈ KgH X u p → x ∈ (unitaryLevelLocalComponent X hb u p.1).subgroupOf (KvH X u p.1)
def HImU (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X) : Prop :=
  ∀ ρ : KvH X u p.1 →* GL (Fin D.R.k) (ZMod (gOf p)), Function.Surjective ρ →
    (∀ x, ρ x = 1 ↔ x ∈ KgH X u p) →
    Nat.card (((unitaryLevelLocalComponent X hb u p.1).subgroupOf (KvH X u p.1)).map ρ) = ukC D.R.k (gOf p)
def LocRedParts : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (_hK : X.LevelSubgroupCharacter) (u : D.what₂.Word),
    X.MeasTie hb → X.LevelSubgroupNormalized → ∀ p : TypX X,
      MassDataIdxSteps.StResZ X p ∧ HLatGL X u p ∧ HKerIn X hb u p ∧ HImU X hb u p
end PIW.MassDataColumns


