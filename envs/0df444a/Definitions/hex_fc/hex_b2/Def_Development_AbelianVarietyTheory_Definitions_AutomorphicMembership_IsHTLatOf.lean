-- Prove2me | Definitions.hex_fc.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHTLatOf
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHTLatOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:02:44.629401+00:00
-- url     : https://prove2.me/theorems/fcb254bf-20f0-5fe1-81fe-1c7352c5a6c2
-- title:
--   Is HTLat Of
-- statement:
--   Definitions and structural lemmas for Is HTLat Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsHTLatOf.lean

import Mathlib
import Definitions.hex_6e.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocStOfLoc
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsFiniteQCHomModOfExact
import Definitions.hex_a8.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentFlagVec
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChtTrueYEta
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dc.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefSetNonemptyOfNonneg
import Definitions.hex_d2.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullbackAndTensorModule
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RestrictionPoincareBundle
import Definitions.hex_48.hex_37.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostUnitAddConjEqOne
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsGrpPullbackPtC
import Definitions.hex_49.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EvlTrueIncTInjective
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentEquiv
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FibLatPreSubSpanSubLe
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3b.hex_d8.Thm_GlobalTheory_LocM_At_isGrpPullback_htToMdl
import Theorems.hex_49.hex_9d.Thm_GlobalTheory_LocM_SharedLaws_lawSt
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.LocM
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
def IsHTLatOf {ct : At S κ p} (hm : HTmSt ct (shfTrue ct) (htpTrue ct)) (B : ct.Mdl) (L : Lat B) : Prop :=
  (∃ n, 3 ≤ n ∧ hm.IsHTBlowup B (ct.Xn n)) ∧ ∀ y : ct.Pt B,
    letI : Fact p.Prime := ⟨ct.hp⟩; letI := A.H.starRing
    hm.omPat y = (GlobalTheory.HTSheaf.fibLat (ct.isGrpPullback_htToMdl y) L.N).toAddSubgroup
def stagesOf (ct : At S κ p) (hm : HTmSt ct (shfTrue ct) (htpTrue ct)) (jt : JetSt ct (uniTrue ct) (thgTrue ct)) : Stages ct where
  lw := SharedLaws.lawSt _ _ _ _ _ _ _ ct
  mo := motTrue ct
  sh := shfTrue ct
  fg := flgOf ct (IsHTLatOf hm)
  fr := frmTrue ct
  ch := chtTrue ct
  tr := torTrue ct
  fj := fjTrue ct
  un := uniTrue ct
  tb := thbTrue ct
  ky := keyTrue ct
  bd := bdyTrue ct
  tg := thgTrue ct
  jt := jt
  ev := evlTrue ct
  hq := htpTrue ct
  hm := hm
  cd := crdTrue ct
  cr := crhOf ct (IsHTLatOf hm) (classFam (IsHTLatOf hm))
abbrev HTmFam (D : D7) : Type 1 := ∀ (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (ct : At S κ p),
  HTmSt ct (shfTrue ct) (htpTrue ct)
abbrev JetFam (D : D7) : Type 1 := ∀ (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (ct : At S κ p),
  JetSt ct (uniTrue ct) (thgTrue ct)
def stOf (hm : HTmFam D) (jt : JetFam D)  (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) : StFam S κ :=
  ⟨fun {p} ct => stagesOf ct (hm A N j S κ p ct) (jt A N j S κ p ct), alpOf D, fun _ => rfl⟩
end GlobalTheory.LocM


