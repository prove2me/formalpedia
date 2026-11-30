-- Prove2me | Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:11.883158+00:00
-- url     : https://prove2.me/theorems/2fa1707e-0401-48e5-a9cd-d58a43d16ade
-- title:
--   Idx Prod
-- statement:
--   Definitions and structural lemmas for Idx Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/IdxProd.lean

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
import Theorems.hex_df.hex_10.Thm_PI_MassDataKppVolLemmas_Bridge_mem_Kf_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.MassDataKppVolLemmas
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
  Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open Formalism.MainNotions.S (AutInst)
def KsetSub (I : AutInst) : Subgroup I.Gf :=
  (Formalism.UG.stabGL I.Lf).comap (Formalism.UG.UPts I.cm.sig I.J (Af I.F)).subtype
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
def levelSubgroupOfCharacter (hK : X.LevelSubgroupCharacter) : Subgroup X.B.I.Gf where
  carrier := X.K2
  one_mem' := hK.1
  mul_mem' {a b} ha hb := hK.2.1 a ha b hb
  inv_mem' {a} ha := hK.2.2.1 a ha
def KvSub (p : TypX X) : Subgroup (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) :=
  (Kloc p.1 (lamS X)).comap (HR (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J).subtype
theorem IP_KvS (p : TypX X) : KvS X p = KvSub X p := by
  rw [KvS]
  exact Subgroup.closure_eq (KvSub X p)
theorem piV_mem_KvS (p : TypX X) (x : X.B.I.Gf) (hx : x ∈ X.B.I.Kset) :
    piV X.B.I p.1 (tf X.B.I hb x) ∈ KvS X p := by
  rw [IP_KvS]
  have h := (Bridge_mem_Kf_iff X.B.I hb x).2 hx
  rw [Kf, Subgroup.mem_iInf] at h
  exact h p.1
def phiK : KsetSub X.B.I →* ∀ p : TypX X, KvS X p :=
  MonoidHom.pi fun p => MonoidHom.codRestrict
    (((piV X.B.I p.1).comp (tfHom X.B.I hb)).comp (KsetSub X.B.I).subtype) (KvS X p)
    (fun x => piV_mem_KvS X hb p x.1 x.2)
end PI.MassDataKppVolLemmas


