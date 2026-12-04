-- Prove2me | Definitions.hex_68.hex_d7.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraFinal
-- name    : Formalism_SharpRestriction_InertJacobiLevels_ExtraFinal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T06:50:42.943694+00:00
-- url     : https://prove2.me/theorems/68d7bd87-fa23-51d0-b72f-1bd8f0a83084
-- title:
--   Extra Final
-- statement:
--   Definitions and structural lemmas for Extra Final, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraFinal.lean

import Definitions.hex_3e.hex_05.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraF
import Definitions.hex_41.hex_f2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmExtra
import Definitions.hex_5a.hex_89.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraH
import Definitions.hex_3d.hex_df.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_30.hex_30.Thm_Formalism_MainNotions_Inhab_fval_zero_of_tw
import Theorems.hex_3a.hex_40.Thm_Formalism_MainNotions_Inhab_recX_mjH
import Theorems.hex_8c.hex_29.Thm_Formalism_MainNotions_Inhab_recX_shape
import Theorems.hex_26.hex_cc.Thm_Formalism_MainNotions_Inhab_recX_ties
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
section RecF
variable (D1 : D7) (W : TwGap D1) (large₂ : LevGapD D1) (h0 : ∀ u, Module.finrank ℂ (D1.mem u).A.Mu0 = 0)
  (sc : Scale) (eOf : ℕ → ℕ)
def recF : D7 := recX D1 W large₂ h0 (rOfB (large₂.withTw W).recS sc) eOf (baseB (large₂.withTw W).recS)
def recF_gatT : GatTies (recF D1 W large₂ h0 sc eOf) :=
  recX_gatT D1 W large₂ h0 (rOfB (large₂.withTw W).recS sc) eOf (baseB (large₂.withTw W).recS)
def recF_more
    (hmt : ∀ w, (((D1.what₂.places.resChar w : ℕ) : ℝ) ≤ sc.X'' D1.R.n ∨
      D1.what₂.places.resChar w ∈ ({D1.host.d, D1.host.g 0, D1.host.g 1} : Finset ℕ)) ↔ D1.what₂.muAt w ≠ D1.what₂.mu0)
    (hA : ∀ j w, D1.what₂.Aj j w = 0) :
    RecMore (recF D1 W large₂ h0 sc eOf) (recF_gatT D1 W large₂ h0 sc eOf) sc where
  mu_tw := fun w hw L hL j _ _ =>
    fval_zero_of_tw (D := recF D1 W large₂ h0 sc eOf) (fun w => (hmt w).1) w hw L hL j
  Aj0 := fun w _ j _ _ => hA j w
  S0 := ∅
  mu_0 := fun w hw => ((hmt w).2 hw).elim Or.inl (fun h => Or.inr (Or.inl h))
  pos := fun _ X hbs hsc => posHypB (large₂.withTw W).recS h0 sc eOf X hbs hsc
def recF_ex (hS : ServedGap) (hGa : GaugeGap) (S : Shape0 D1)
    (hV : ∀ i j b k Q ψ, Subsingleton (W.nexp.MtV i j b k Q ψ)) (hF : ∀ i j b, Subsingleton (W.nexp.Fm i j b))
    (t : Ties (withTw D1 W)) (hb : Function.Bijective D1.embE) (hk : DV.KapDef D1)
    (hdu : ∀ u, ((D1.mem u).A.duStar : ℝ) = StandardLattice.duStarU D1 u) (hDs : D1.what₂.Dstar = StandardLattice.DstarD D1) :
    RecExtra (recF D1 W large₂ h0 sc eOf) eOf where
  shape := recX_shape D1 W large₂ h0 _ eOf _ S hV hF
  ties := recX_ties D1 W large₂ h0 _ eOf _ t
  X := recX_X D1 W large₂ h0 _ eOf _ S
  mjH := recX_mjH D1 W large₂ h0 _ eOf _ S
  kapR := rfl
  ep_tie := fun _ _ _ => rfl
  kap_def := hk
  duStar_def := hdu
  Dstar_def := hDs
  cover := W.cover
  le := recX_le D1 W large₂ h0 _ eOf _
  served := recX_served D1 W large₂ h0 _ eOf _ hS hb
  gauge := hGa _ _ _
end RecF
def PdeSplit {R : Ranks} (H : Host R) : Prop :=
  (Ideal.primesOver (Ideal.span {(H.pde : ℤ)}) (𝓞 H.E)).ncard = Module.finrank ℚ H.E ∧
    (Ideal.primesOver (Ideal.span {(H.pde' : ℤ)}) (𝓞 H.E)).ncard = Module.finrank ℚ H.E
def FdegAll : Prop := ∀ (R : Ranks) (h : HCParam R), FdegUniq R h
open Classical in

def twOf {R : Ranks} (H : Host R) (sc : Scale) : (@placesOf H.E _ _ H.cmStar).Pl → Bool :=
  fun w => decide ((((@placesOf H.E _ _ H.cmStar).resChar w : ℕ) : ℝ) ≤ sc.X'' R.n ∨
    (@placesOf H.E _ _ H.cmStar).resChar w ∈ ({H.d, H.g 0, H.g 1} : Finset ℕ))
end Formalism.MainNotions.Inhab
end


