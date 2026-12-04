-- Prove2me | Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameDegreeZeroFormsSelf
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameDegreeZeroFormsSelf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T14:20:51.998515+00:00
-- url     : https://prove2.me/theorems/e60c40ca-4a0d-5d5c-8617-e0a4752b834a
-- title:
--   Same Degree Zero Forms Self
-- statement:
--   Definitions and structural lemmas for Same Degree Zero Forms Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SameDegreeZeroFormsSelf.lean

import Mathlib
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_a1.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RefilledStagesRecord
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_c4.hex_58.Thm_Formalism_L2_SG_RowDict_dall_eq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_fc.hex_a0.Thm_PI_WeylForKWork_DimensionInduction_into

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.SRe
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.SG.RowDict Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure SPack (D : D7) (F : ∀ u, Forms0 D u) where
  X : HidaSetting D
  hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I
  Y : Formalism.L2.SG.Full.Full X
  fin : FinX Y
  ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ
  measTie : X.MeasTie hb
  ψ_char : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCharAF X.B.I.F ψ
  ψ_std : Formalism.L2.SG.LocVol.IsStdChar ψ
  measCompat : Formalism.L2.SG.MassDataConc.MeasCompatψ X ψ
  locCompat : ∀ w, Formalism.L2.SG.LocVol.LocCompatX X ψ w
  tr : ∀ u, Transport X u (F u)
  into : ∀ u, ColDictInto X (tr u) Y.hK
  bij : ∀ u, ColDictBij X (tr u) Y.hK
  lev : ∀ u, LevelMatch X (tr u) Y.hK
  isom : ∀ u, ColDictIsom X (tr u) Y.hK (Y.cs u) (fin.shInj u)
  inst : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D
  G : GoodOp X

  pin : ∀ x : X.B.I.E, HEq (X.ιE x) x
structure SRest {D : D7} {F : ∀ u, Forms0 D u} (P : SPack D F) where
  hI : SIso D.s (sOf P.fin)
  autTie : Formalism.MainNotions.S.AutTie D P.X.B P.X.pl
  colPin : ∀ (u : D.what₂.Word) (x : D.s.Cu u),
    colDict P.X (P.tr u) P.Y.hK (P.into u) (P.bij u) (hI.eCu u x) = D.s_Cu u x
  j : D.what₂.EE ≃ₗᵢ[ℂ] EEC P.X P.G
  rowPin : ∀ x : D.what₂.EE, hI.eHH (D.sEE x) = conjHH P.X P.G (j x)
  locTied : Formalism.L2.SG.Pf.LocCP.LocTied D
def SRest.toSTies {D : D7} {F : ∀ u, Forms0 D u} {P : SPack D F} (S : SRest P) : Formalism.L2.SG.SpectralTiesReal.STies D where
  X := P.X
  hb := P.hb
  Y := P.Y
  hI := fun _ => S.hI
  ψ := P.ψ
  autTie := S.autTie
  measTie := P.measTie
  ψ_char := P.ψ_char
  ψ_std := P.ψ_std
  measCompat := P.measCompat
  locCompat := P.locCompat
theorem SRest.rowTie {D : D7} {F : ∀ u, Forms0 D u} {P : SPack D F} (S : SRest P) : RowDictTie P.X P.G S.hI.eHH :=
  ⟨S.j, S.rowPin⟩
def SPack.toNew {D : D7} {F : ∀ u, Forms0 D u} (P : SPack D F) (hD : Module.finrank ℂ (HHX P.X) = D.what₂.Dall)
    (j : D.what₂.EE ≃ₗᵢ[ℂ] EEC P.X P.G) : SNew D where
  s := sOf P.fin
  s_HH := hD
  s_Cu := fun u => colDictT P.X (P.tr u) P.Y.hK (P.fin.shInj u) (P.into u) (P.bij u)
  s_PlF := Equiv.refl _
  s_Cu_isom := fun u x y => P.isom u x y
  sEE := (conjHH P.X P.G).comp j.toLinearIsometry
def SameDegreeZeroForms {D : D7} (Z : SNew D) (F : ∀ u, Forms0 D u) (F' : ∀ u, Forms0 (reS D Z) u) : Prop :=
  ∀ u : D.what₂.Word, (F' u).cls0.lev = (F u).cls0.lev ∧ (F' u).cls0.y = (F u).cls0.y ∧ (F' u).val0.eY = (F u).val0.eY
example (D : D7) (x : (Formalism.L2.SG.InstExistsPf.instanceOfRecord D).I.E) : HEq ((Formalism.L2.SG.InstExistsPf.instanceOfRecord D).ιE x) x := HEq.rfl
theorem SRest.finrank_HHX {D : D7} {F : ∀ u, Forms0 D u} {P : SPack D F} (S : SRest P) :
    Module.finrank ℂ (HHX P.X) = D.what₂.Dall :=
  (dall_eq P.X S.hI.eHH).symm
end GlobalTheory.Mem.SRe
end


