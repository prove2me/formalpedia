-- Prove2me | Definitions.hex_e5.hex_0f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MapZeroS
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_MapZeroS
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:38:21.525642+00:00
-- url     : https://prove2.me/theorems/e50f990c-e835-5070-959a-368ce157e83e
-- title:
--   Map Zero S
-- statement:
--   Definitions and structural lemmas for Map Zero S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
namespace UpperTheory.Kun
variable {R : Type} [CommRing R]
abbrev sh (Q : Cx R) : Cx R := (CategoryTheory.shiftFunctor (Cx R) (-1 : ℤ)).obj Q
abbrev LL (I Q : Cx R) : Cx R := I ⊞ sh Q
def c₁ {I Q : Cx R} {T : Scheme.{0}} {s : ℤ} : Sec ((LL I Q).X s) T →+ Sec (I.X s) T :=
  ((((biprod.fst : LL I Q ⟶ I).f s).hom.app (op T)).hom).toAddMonoidHom
def c₂ {I Q : Cx R} {T : Scheme.{0}} {s : ℤ} : Sec ((LL I Q).X s) T →+ Sec (Q.X (s + -1)) T :=
  ((((biprod.snd : LL I Q ⟶ sh Q).f s).hom.app (op T)).hom).toAddMonoidHom
def cc {I Q : Cx R} {T : Scheme.{0}} {s : ℤ} (a : Sec (I.X s) T) (b : Sec (Q.X (s + -1)) T) : Sec ((LL I Q).X s) T :=
  Sec.map ((biprod.inl : I ⟶ LL I Q).f s) a + Sec.map ((biprod.inr : sh Q ⟶ LL I Q).f s) (show Sec ((sh Q).X s) T from b)
def psi (W : Scheme.{0}) {I Q P : Cx R} (μ : Pair Q P I) (z : Sec (P.X 1) W) (T : Scheme.{0}) (s : ℤ) :
    Sec ((LL I Q).X s) T →+ Sec (I.X s) (W ⨯ T) :=
  AddMonoidHom.mk' (fun x => Sec.res (prod.snd : W ⨯ T ⟶ T) (c₁ x) +
      s.negOnePow • μ.mul (W ⨯ T) (s + -1) 1 s (by omega) (Sec.res (prod.snd : W ⨯ T ⟶ T) (c₂ x)) (Sec.res (prod.fst : W ⨯ T ⟶ W) z))
    (fun x y => by
      simp only [map_add, LinearMap.add_apply, smul_add]
      abel)
def inL {K I Q : Cx R} {m n : ℤ} (h : m + 1 = n) (α₁ : Cocycle K I n) (α₂ : Cocycle K Q m) : Cocycle K (LL I Q) n :=
  zcomp α₁ (Cocycle.ofHom (biprod.inl : I ⟶ LL I Q)) (add_zero n) +
    ((n.negOnePow : ℤˣ) : ℤ) • zcomp (α₂.rightShift (-1) n (by omega)) (Cocycle.ofHom (biprod.inr : sh Q ⟶ LL I Q)) (add_zero n)
def sg {X : Scheme.{0}} {I : Cx R} {n : ℤ} (α : Cocycle ((chains R).obj (sch.obj X)) I n) : Sec (I.X n) X :=
  ev α.1 0 n (by simp) X (𝟙 X)
end UpperTheory.Kun
namespace UpperTheory.Kun
variable {R : Type} [CommRing R]
end UpperTheory.Kun


