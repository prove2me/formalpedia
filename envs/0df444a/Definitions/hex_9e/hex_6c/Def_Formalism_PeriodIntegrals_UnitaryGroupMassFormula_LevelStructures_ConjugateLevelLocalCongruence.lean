-- Prove2me | Definitions.hex_9e.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelLocalCongruence
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelLocalCongruence
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:52:50.956469+00:00
-- url     : https://prove2.me/theorems/9e6c3dd5-c4b5-5b59-9d39-71cde0fed5b8
-- title:
--   Conjugate Level Local Congruence
-- statement:
--   Definitions and structural lemmas for Conjugate Level Local Congruence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/ConjugateLevelLocalCongruence.lean

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_67.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelLeMaximalCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
def CompH : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (w : D.what₂.Word) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 X.B.I.F))
    (h : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J), h ∈ Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X w) →
    haMap X.B.I.cm.sig X.B.I.J (evalV X.B.I.F v) h ∈ Hsub (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J (frameOf X w)
def CompK : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 X.B.I.F))
    (h : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J),
    h ∈ Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) →
    haMap X.B.I.cm.sig X.B.I.J (evalV X.B.I.F v) h ∈
      Kv X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) v
def ConjugateLevelIsSubgroup : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I), X.LevelSubgroupCharacter → ∀ w : D.what₂.Word,
    (1 : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) ∈ K2u X hb w ∧
    (∀ x ∈ K2u X hb w, ∀ y ∈ K2u X hb w, x * y ∈ K2u X hb w) ∧ (∀ x ∈ K2u X hb w, x⁻¹ ∈ K2u X hb w)
def SurjKH : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (w : D.what₂.Word)
    (t : ∀ p : TypX X, HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J),
    (∀ p, t p ∈ Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X w)) →
    (∀ p, t p ∈ Kv X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) p.1) →
    ∃ h ∈ Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X w),
      h ∈ Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) ∧
      ∀ p, haMap X.B.I.cm.sig X.B.I.J (evalV X.B.I.F p.1) h = t p
def ConjugateLevelLocalCongruence : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I), X.LevelSubgroupCharacter → X.LevelSubgroupNormalized → ∀ (w : D.what₂.Word)
    (h : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J), h ∈ Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X w) →
    h ∈ Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) →
    (∀ p : TypX X, haMap X.B.I.cm.sig X.B.I.J (evalV X.B.I.F p.1) h ∈
      compSet X.B.I.cm.sig X.B.I.J (K2u X hb w) p.1) → h ∈ K2u X hb w
section Der
variable {D : D7} (X : HidaSetting D)
def KvS (v : IsDedekindDomain.HeightOneSpectrum (𝓞 X.B.I.F)) : Subgroup (HA (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J) where
  carrier := Kv X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) v
  one_mem' := Subgroup.one_mem (Kloc (E := X.B.I.E) v (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)))
  mul_mem' := fun {_ _} ha hb => Subgroup.mul_mem (Kloc (E := X.B.I.E) v (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))) ha hb
  inv_mem' := fun {_} ha => Subgroup.inv_mem (Kloc (E := X.B.I.E) v (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))) ha
def concreteLevelAdelicSubset (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (hg : ConjugateLevelIsSubgroup) (w : D.what₂.Word) :
    Subgroup (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) where
  carrier := K2u X hb w
  one_mem' := (hg X hb hK w).1
  mul_mem' := fun {a b} ha hb' => (hg X hb hK w).2.1 a ha b hb'
  inv_mem' := fun {a} ha => (hg X hb hK w).2.2 a ha
def compHom (ha : CompH) (hk : CompK) (w : D.what₂.Word) :
    ↥((Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))).subgroupOf
        (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X w))) →*
      ((p : TypX X) → ↥((KvS X p.1).subgroupOf (Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X w)))) where
  toFun x := fun p => ⟨⟨haMap X.B.I.cm.sig X.B.I.J (evalV X.B.I.F p.1) x.1.1, ha X w p.1 x.1.1 x.1.2⟩,
    hk X p.1 x.1.1 (Subgroup.mem_subgroupOf.1 x.2)⟩
  map_one' := by
    funext p
    apply Subtype.ext; apply Subtype.ext
    exact map_one _
  map_mul' := by
    intro x y
    funext p
    apply Subtype.ext; apply Subtype.ext
    exact map_mul _ _ _
end Der
end MassDataLevelSSteps


