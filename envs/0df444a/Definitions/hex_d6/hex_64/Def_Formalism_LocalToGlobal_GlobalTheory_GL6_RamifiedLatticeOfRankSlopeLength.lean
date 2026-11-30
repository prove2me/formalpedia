-- Prove2me | Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T19:15:14.787028+00:00
-- url     : https://prove2.me/theorems/d6649521-225c-5732-816f-9270c08bad5b
-- title:
--   Ramified Lattice Of Rank Slope Length
-- statement:
--   Definitions and structural lemmas for Ramified Lattice Of Rank Slope Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedLatticeOfRankSlopeLength.lean

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_8f.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CoordMapInjective
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_ba.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleOfSplitAndRoundTrips
import Theorems.hex_2f.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_comm_distinct_places
import Theorems.hex_67.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_dilation_commute_distinct
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Classical
variable {D : D7} {u : D.what₂.Word}
def levelZeroValues (Tf : FormsTied D u) : Submodule ℂ ((D.mem u).C.Y 0 → ℂ) :=
  (ValC (gramC (gramN D 0 (Nat.zero_le _)) (embT D)) ((D.fm u).lam 0)).comap
    (LinearMap.funLeft ℂ ℂ (Tf.val 0 (Nat.zero_le _)).eY.symm)
def t2xR (v : (D.mem u).A.vT) : ((D.mem u).A.Fv v)ˣ →* Module.End ℂ (D.mem u).A.Mu0 where
  toFun a := ((D.mem u).A.rhoT v a).restrict (fun φ hφ => (D.mem u).A.Mu0_stable v a (Submodule.mem_map_of_mem hφ))
  map_one' := by
    apply LinearMap.ext; intro φ; apply Subtype.ext
    show (D.mem u).A.rhoT v 1 φ.1 = φ.1
    rw [map_one]; rfl
  map_mul' a b := by
    apply LinearMap.ext; intro φ; apply Subtype.ext
    show (D.mem u).A.rhoT v (a * b) φ.1 = (D.mem u).A.rhoT v a ((D.mem u).A.rhoT v b φ.1)
    rw [map_mul]; rfl
def t2xU (v : (D.mem u).A.vT) [Fact (D.mem u).A.T.Prime] : ((D.mem u).A.Fv v)ˣ ≃* (ZMod (D.mem u).A.T)ˣ :=
  Units.mapEquiv (FiniteField.ringEquivOfCardEq (by rw [(D.mem u).A.card_Fv v, ZMod.card])).toMulEquiv
theorem diamond_eq_rho (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) (ψ : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) :
    Formalism.MainNotions.product_first_zeroth_parts.dia D u 0 v a ψ = (D.mem u).A.rhoT v a ψ :=
  funext fun c => ((D.fm u).rhoT_dil v a ψ c).symm
def t2xRv [Fact (D.mem u).A.T.Prime] (v : (D.mem u).A.vT) :
    (ZMod (D.mem u).A.T)ˣ →* Module.End ℂ (D.mem u).A.Mu0 :=
  (t2xR v).comp (t2xU v).symm.toMonoidHom
theorem rho_ops_commute_distinct [Fact (D.mem u).A.T.Prime] (Tf : FormsTied D u) (hE : DiamondElementsExist Tf) :
    Pairwise fun v v' => ∀ x y, Commute (t2xRv (D := D) (u := u) v x) (t2xRv v' y) := by
  intro v v' hvv x y
  apply LinearMap.ext; intro φ; apply Subtype.ext
  show (D.mem u).A.rhoT v ((t2xU v).symm x) ((D.mem u).A.rhoT v' ((t2xU v').symm y) φ.1) =
    (D.mem u).A.rhoT v' ((t2xU v').symm y) ((D.mem u).A.rhoT v ((t2xU v).symm x) φ.1)
  have hφ : φ.1 ∈ (D.fm u).Fi 0 := by rw [(D.fm u).Fi_zero]; exact φ.2
  have := diamond_comm_distinct_places Tf hE 0 (Nat.zero_le _) v' v (Ne.symm hvv) ((t2xU v).symm x) ((t2xU v').symm y) φ.1 hφ
  rw [diamond_eq_rho, diamond_eq_rho, diamond_eq_rho, diamond_eq_rho] at this
  exact this
def t2xRho [Fact (D.mem u).A.T.Prime] (Tf : FormsTied D u) (hE : DiamondElementsExist Tf) :
    ((D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) →* Module.End ℂ (D.mem u).A.Mu0 :=
  MonoidHom.noncommPiCoprod t2xRv (rho_ops_commute_distinct Tf hE)
def t2xDv [Fact (D.mem u).A.T.Prime] (v : (D.mem u).A.vT) :
    (ZMod (D.mem u).A.T)ˣ →* Function.End ((D.mem u).C.cls 0) where
  toFun h := (D.fm u).dil 0 v ((t2xU v).symm h)
  map_one' := by
    funext c
    show (D.fm u).dil 0 v ((t2xU v).symm 1) c = c
    rw [map_one, (D.fm u).dil_one]
  map_mul' a b := by
    funext c
    show (D.fm u).dil 0 v ((t2xU v).symm (a * b)) c =
      (D.fm u).dil 0 v ((t2xU v).symm a) ((D.fm u).dil 0 v ((t2xU v).symm b) c)
    rw [map_mul, (D.fm u).dil_mul]
theorem diamond_ops_commute_distinct [Fact (D.mem u).A.T.Prime] (Tf : FormsTied D u) (hE : DiamondElementsExist Tf) :
    Pairwise fun v v' => ∀ x y, Commute (t2xDv (D := D) (u := u) v x) (t2xDv v' y) := by
  intro v v' hvv x y
  funext c
  obtain ⟨ka, hka, δa, ha⟩ := hE 0 (Nat.zero_le _) v ((t2xU v).symm x)
  obtain ⟨kb, hkb, δb, hb⟩ := hE 0 (Nat.zero_le _) v' ((t2xU v').symm y)
  exact dilation_commute_distinct Tf v v' hvv _ _ ka kb hka hkb δa δb ha hb c
def t2xAc [Fact (D.mem u).A.T.Prime] (Tf : FormsTied D u) (hE : DiamondElementsExist Tf) :
    ((D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) →* Function.End ((D.mem u).C.cls 0) :=
  MonoidHom.noncommPiCoprod t2xDv (diamond_ops_commute_distinct Tf hE)
section ModelOf
variable {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc}
end ModelOf
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end


