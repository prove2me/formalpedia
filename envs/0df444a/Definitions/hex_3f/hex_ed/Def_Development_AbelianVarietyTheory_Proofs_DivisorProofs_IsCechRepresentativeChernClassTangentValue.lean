-- Prove2me | Definitions.hex_3f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCechRepresentativeChernClassTangentValue
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCechRepresentativeChernClassTangentValue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:42:24.35477+00:00
-- url     : https://prove2.me/theorems/3fedc879-bc34-5c0e-a4b4-5a3f9990199a
-- title:
--   Is Cech Representative Chern Class Tangent Value
-- statement:
--   Definitions and structural lemmas for Is Cech Representative Chern Class Tangent Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCechRepresentativeChernClassTangentValue.lean

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundarySndTr
import Definitions.hex_d8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormAbelianVarietyTranslateValue
import Definitions.hex_d4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogChernCocycleContractionInvariantFieldTrivialiStatement
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_71.hex_2a.Thm_GlobalTheory_Specialise_Specializes_le_preimage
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechKS
section ChernRep
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]
def chernRepEv1 {I : Type} {U : I → A.left.Opens} (β : C1 (OSmall U))
    {T T' : Thick (dp0 K) (A.hom ≫ 𝟙 (Sp K))} (φ : T ⟶ T') (h : ∃ i, ⊤ ≤ T.x ⁻¹ᵁ U i) : T'.B :=
  β ⟨T, h⟩ ⟨T', h.imp fun _ ↦ φ.le_preimage⟩ ⟨φ⟩
variable {I : Type} {U : I → A.left.Opens}
def cochainTangentDiffCoeff (β : C1 (OSmall U)) {v : epsR K ⟶ A} (hv : IsTangent v) : PtFn (A.hom ≫ 𝟙 (Sp K)) :=
  open Classical in fun P ↦ if h : ∃ i, P.In (U i) then
    TrivSqZeroExt.snd (R := P.B) (chernRepEv1 β P.sec h - chernRepEv1 β (P.tan hv) (h.imp fun _ e ↦ e.tr hv))
  else 0
def cupContractionCorrectionTerm (c : Z1 (O (dp0 K) (A.hom ≫ 𝟙 (Sp K)))) (ω : Form (A.hom ≫ 𝟙 (Sp K))) {v : epsR K ⟶ A}
    (hv : IsTangent v) : PtFn (A.hom ≫ 𝟙 (Sp K)) :=
  fun P ↦ -TrivSqZeroExt.snd (R := P.B) ((ev c P.sec - ev c (P.tan hv)) * ev ω.1 (P.tan hv))
end ChernRep
end GlobalTheory.CechKS


