-- Prove2me | Definitions.hex_8a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsDef
-- name    : Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsDef
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T08:44:30.329136+00:00
-- url     : https://prove2.me/theorems/8a41a0cf-a787-4762-a505-8c71bdd6c9bf
-- title:
--   Proof Row Tie Vals Def
-- statement:
--   Definitions and structural lemmas for Proof Row Tie Vals Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsDef.lean

import Definitions.hex_7a.hex_bd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValK
import Theorems.hex_bc.hex_94.Thm_Formalism_BaseCaseIdentities_HasWt_add
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a8.hex_27.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_act
import Theorems.hex_e1.hex_8d.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
structure IsEndo (Y : FBChart C V O dd) (φ : Pt C 1 dd) : Prop where
  int : ∀ i, IntS V (φ i)
  cc : ∀ i, MvPowerSeries.constantCoeff (φ i) = 0
  add : comp1 φ (addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C (n := 2) dd 1)) =
    addOf Y.B.G.F (comp1 φ (pt C (n := 2) dd 0)) (comp1 φ (pt C (n := 2) dd 1))
structure GmPack (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
    (γ γ' : Fin 2 → Fin 2 → Pt C 1 dd) : Prop where
  endo : ∀ r s, IsEndo Y (γ r s)
  endo' : ∀ r s, IsEndo Y (γ' r s)
  comm : ∀ r s a, comp1 (γ r s) (Y.B.A.act a) = comp1 (Y.B.A.act a) (γ r s)
  comm' : ∀ r s a, comp1 (γ' r s) (Y.B.A.act a) = comp1 (Y.B.A.act a) (γ' r s)
  lin : ∀ r s c, linAct (γ r s) (p.e c) = p.gm (p.ty0 c) r s • p.e c
  lin' : ∀ r s c, linAct (γ' r s) (p.e c) = p.gm (p.ty0 c + p.hd) r s • p.e c
  img : ∀ r s (v : Fin dd → C), ∃ b : I0 → C, linAct (γ r s) v = ∑ c, b c • p.e c
  img' : ∀ r s (v : Fin dd → C), ∃ b : I0 → C, linAct (γ' r s) v = ∑ c, b c • p.e c
  adj : ∀ r s, IntS V (FB.expS C (ev (n := 2) ![comp1 (γ r s) (pt C dd 0), pt C dd 1] Y.h -
    ev (n := 2) ![pt C dd 0, comp1 (γ' r s) (pt C dd 1)] Y.h))
def GmPackSt (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0) : Prop :=
  ∃ γ γ' : Fin 2 → Fin 2 → Pt C 1 dd, GmPack Y p γ γ'
end Formalism.L2.FormalSeriesBounds


