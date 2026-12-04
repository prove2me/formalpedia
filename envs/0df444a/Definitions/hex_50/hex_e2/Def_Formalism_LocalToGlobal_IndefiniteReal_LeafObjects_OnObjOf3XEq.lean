-- Prove2me | Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:24:51.193245+00:00
-- url     : https://prove2.me/theorems/50e27a5c-3b36-57fc-aeef-4838f4764cb5
-- title:
--   On Obj Of3 XEq
-- statement:
--   Definitions and structural lemmas for On Obj Of3 XEq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/OnObjOf3XEq.lean

import Definitions.hex_ea.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_MirabolicInclusion
import Definitions.hex_df.hex_2b.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_FunObj
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_ab.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundSingleLiftOfDefinitions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.IndefR.Obj
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.IndefR.Links
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
abbrev Sb3 (R : RealDat3 D A3 Ks) (F : Face3 D A3) := (R.toCx3 F).data F.cr false
abbrev xAt3 (F : Face3 D A3) (R : RealDat3 D A3 Ks) : ℝ := (F.fc (R.toCx3 F).zs).Z.x
def onObjOf3 (R : RealDat3 D A3 Ks) (F : Face3 D A3) (c : OnConst) (I : OnIn R.toRealDat) :
    OnObj (Sb3 R F) (OnP R.toRealDat) c :=
  onMk R.toRealDat F.lv2 (Sb3 R F) (Equiv.refl _)
    (fun j => Fintype.linearCombination D.what₂.LL (R.toRealDat.bL F.lv2 false j)) (xAt3 F R) c I
abbrev baseDefiniteSide (R : RealDat3 D A3 Ks) (F : Face3 D A3) : DefSide A3.fam3.base3 := Formalism.IndefR.Cx.lv (F.fc (R.toCx3 F).zs) false
abbrev FunIn3 (R : RealDat3 D A3 Ks) (F : Face3 D A3) : Type 1 := FunInD D (baseDefiniteSide R F)
def funObjOf3 (R : RealDat3 D A3 Ks) (F : Face3 D A3) (J : FunIn3 R F) : FunData D.what₂.LL (baseDefiniteSide R F) :=
  funMk D (baseDefiniteSide R F) J
section Ties
variable (R : RealDat3 D A3 Ks) (F : Face3 D A3) (c : OnConst) (I : OnIn R.toRealDat)
end Ties
section Depth
open Formalism.L2.Pj
def OnIn.withDepth {A' : FamIn D.what₂.LL G Pl0 T D.R.m} {R : RealDat D A' Ks} (I : OnIn R) (Tc : CoreJ D) (Dd : DepData D.host.E)
    [NumberField.IsCMField D.host.E] [StarRing (𝓞 D.host.E)]
    [Algebra (𝓞 Tc.Q.c.F) (𝓞 D.what₂.LL)] [Algebra.IsIntegral (𝓞 Tc.Q.c.F) (𝓞 D.what₂.LL)]
    [Algebra (𝓞 D.host.E) D.what₂.LL] : OnIn R :=
  { I with
    E := fun v j => EAt (H := Tc.Q.H) (Dw := Tc.Q.Dw ((j : ℕ) + 1)) (l := Tc.Q.l) (Xo := Tc.Q.Xo ((j : ℕ) + 1)) (c := Tc.Q.c)
      Dd v ((j : ℕ) + 1)
    σ := fun _ j => sigAt (H := Tc.Q.H) (Dw := Tc.Q.Dw ((j : ℕ) + 1)) Dd ((j : ℕ) + 1)
    nnK := fun j => nnKAt (H := Tc.Q.H) Dd ((j : ℕ) + 1) }
variable (Tc : CoreJ D) (Dd : DepData D.host.E)
    [NumberField.IsCMField D.host.E] [StarRing (𝓞 D.host.E)]
    [Algebra (𝓞 Tc.Q.c.F) (𝓞 D.what₂.LL)] [Algebra.IsIntegral (𝓞 Tc.Q.c.F) (𝓞 D.what₂.LL)]
    [Algebra (𝓞 D.host.E) D.what₂.LL]
include Tc Dd
def levelObjectWithDepth (R : RealDat3 D A3 Ks) (F : Face3 D A3) (c : OnConst) (I : OnIn R.toRealDat) :
    OnObj (Sb3 R F) (OnP R.toRealDat) c :=
  onObjOf3 R F c (I.withDepth Tc Dd)
end Depth
end Formalism.IndefR.Obj


