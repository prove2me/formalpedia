-- Prove2me | Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T13:58:44.003244+00:00
-- url     : https://prove2.me/theorems/9da8f3e5-4a84-5588-8a55-5986cf5fccd3
-- title:
--   At Norm Rep
-- statement:
--   Definitions and structural lemmas for At Norm Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/AtNormRep.lean

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_af.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexFiniteNonzero
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
  (δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp)
  (M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
def Hyps : Prop :=
  TermStable D u u' ∧ TermEqIff D u u' ∧ TermFun D u u' ∧ PrimeHyp D u (Tu D u') ∧ (VS D).SigOK ∧
    IsRowReps D F0 what₂
def AtNormRep (C : Term D u u' F0 what₂ → Point D.host.E (D.R.rS + 1) →
    LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E) → MatR D → Prop) : Prop :=
  Hyps D u u' F0 what₂ → (∀ p, Formalism.MainNotions.S.LocalSplitGroups.Agree δ M p) →
    ∀ (t : Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1))
      (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (L U : MatR D),
      t.relevant → t.generic → NormRep t w F' L U → Gval (lf D F0) F' ≠ 0 → C t w F' L
def AinSt : Prop :=
  StClosed → AtNormRep D u u' F0 what₂ δ M fun _ w _ _ =>
    (stabInt D u u' δ M w : Set (GLR D)) ⊆ StSet (ptMat w)
def DeltaAE : Prop :=
  (∀ p, Formalism.MainNotions.S.LocalSplitGroups.Agree δ M p) →
    {p : Formalism.MainNotions.S.LocalSplitGroups.PlF D |
      Ring.inverse (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p)) ∉ (D.s.atP p).O}.Finite
def ABddOf : Prop :=
  DeltaAE D δ M → AtNormRep D u u' F0 what₂ δ M fun _ w _ _ => BddDen (stabInt D u u' δ M w)
def ACong : Prop :=
  AtNormRep D u u' F0 what₂ δ M fun _ w _ _ => CongIn (ptMat w) (stabInt D u u' δ M w)
def BinSt : Prop :=
  StClosed → AtNormRep D u u' F0 what₂ δ M fun t w F' L =>
    (stabAut D u u' F0 what₂ t F' L : Set (GLR D)) ⊆ StSet (ptMat w)
def BBdd : Prop :=
  AtNormRep D u u' F0 what₂ δ M fun t _ F' L => BddDen (stabAut D u u' F0 what₂ t F' L)
def BCong : Prop :=
  AtNormRep D u u' F0 what₂ δ M fun t w F' L => CongIn (ptMat w) (stabAut D u u' F0 what₂ t F' L)
end Formalism.L2.SG.Pf.StabilizerIndexVolumes


