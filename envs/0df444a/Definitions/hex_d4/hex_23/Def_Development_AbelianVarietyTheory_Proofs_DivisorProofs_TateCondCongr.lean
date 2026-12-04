-- Prove2me | Definitions.hex_d4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateCondCongr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateCondCongr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T22:31:19.228589+00:00
-- url     : https://prove2.me/theorems/d4232140-d7a2-5554-92f7-340b29c6ac10
-- title:
--   Tate Cond Congr
-- statement:
--   Definitions and structural lemmas for Tate Cond Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateCondCongr.lean

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCoprimeZpow
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.UPelLevel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def TateCond (D : Datum F) (p N : ℕ) {S : Scheme.{0}} (A : Over S) [GrpObj A] (act : OAct (𝓞 F) A) (PP : RigLB A)
    {k : Type} [Field k] (x : Sp k ⟶ S) (lv : D.La → (Over.mk x ⟶ A)) : Prop :=
  ∃ I : TateIsoP D p k (Over.mk x ⟶ A) (fun a g => g ≫ act.act a)
      (fun n g g' c => Out.WeilIs A PP.L n g g' (unitOn c)), ∀ a, lv a = I.ev N a
def IsLevel (D : Datum F) (p N : ℕ) {S : Scheme.{0}} (A : Over S) [GrpObj A] (act : OAct (𝓞 F) A) (PP : RigLB A)
    (T : Over S) (lv : D.La → (T ⟶ A)) : Prop :=
  (∀ a c, lv (a + c) = lv a * lv c) ∧ (∀ a, lv (N • a) = 1) ∧ (∀ (c : 𝓞 F) a, lv (c • a) = lv a ≫ act.act c) ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ T.left),
      TateCond D p N A act PP (x ≫ T.hom) fun a => (Over.homMk x rfl : Over.mk (x ≫ T.hom) ⟶ T) ≫ lv a
end GlobalTheory.UPelLevel


