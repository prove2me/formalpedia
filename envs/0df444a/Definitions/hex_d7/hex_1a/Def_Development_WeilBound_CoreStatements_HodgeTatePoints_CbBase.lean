-- Prove2me | Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:15:02.590847+00:00
-- url     : https://prove2.me/theorems/d71a06c1-0d3f-4c13-a967-38e763f19e98
-- title:
--   Cb Base
-- statement:
--   Definitions and structural lemmas for Cb Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Theorems.hex_d3.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_zero__a29edcfaf6d8
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_77.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_evHom_apply
import Theorems.hex_36.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_X
import Theorems.hex_69.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_add
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_e3.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}
def Z (x : Pt R n d) : Prop := ∀ i, constantCoeff (x i) = 0
def ZZ (b : Fin m → Pt R n d) : Prop := ∀ j i, constantCoeff (b j i) = 0
def ep (b : Fin m → Pt R n d) (x : Pt R m d) : Pt R n d := fun i => ev b (x i)
theorem Z_pt (j : Fin n) : Z (pt R d j) := fun i => by simp [pt]
theorem Z_zero : Z (0 : Pt R n d) := fun i => by simp
theorem ZZ_nil : ZZ (![] : Fin 0 → Pt R n d) := fun j => j.elim0
theorem ZZ_cons {x : Pt R n d} {b : Fin m → Pt R n d} (hx : Z x) (hb : ZZ b) : ZZ (Matrix.vecCons x b) :=
  LogPf.CZ.cons hx hb
theorem Z_ep {b : Fin m → Pt R n d} {x : Pt R m d} (hb : ZZ b) (hx : Z x) : Z (ep b x) :=
  fun i => LogPf.constantCoeff_ev hb (hx i)
theorem Z_add (G : FGLaw R d) {x y : Pt R n d} (hx : Z x) (hy : Z y) : Z (G.add x y) :=
  fun i => LogPf.constantCoeff_ev (ZZ_cons hx (ZZ_cons hy ZZ_nil)) (G.const i)
theorem Z_comp1 {φ : Pt R 1 d} {x : Pt R n d} (hφ : Z φ) (hx : Z x) : Z (comp1 φ x) :=
  fun i => LogPf.constantCoeff_ev (ZZ_cons hx ZZ_nil) (hφ i)
theorem Z_act {O : Type} [CommRing O] {G : FGLaw R d} (A : OAct O G) (a : O) : Z (A.act a) := A.const a
theorem Z_ptPow (p : ℕ) [hp : Fact p.Prime] (j : Fin n) : Z (ptPow R d p j) := fun i => by
  simp [ptPow, hp.out.ne_zero]
theorem evm {b : Fin m → Pt R n d} (hb : ZZ b) (f g : PS R m d) : ev b (f * g) = ev b f * ev b g :=
  LogPf.ev_mul hb f g
theorem eva {b : Fin m → Pt R n d} (hb : ZZ b) (f g : PS R m d) : ev b (f + g) = ev b f + ev b g :=
  LogPf.ev_add hb f g
theorem evz {b : Fin m → Pt R n d} (hb : ZZ b) : ev b (0 : PS R m d) = 0 := LogPf.ev_zero' hb
theorem evsum {b : Fin m → Pt R n d} (hb : ZZ b) {ι : Type} (s : Finset ι) (f : ι → PS R m d) :
    ev b (∑ x ∈ s, f x) = ∑ x ∈ s, ev b (f x) := LogPf.ev_sum hb s f
theorem evprod {b : Fin m → Pt R n d} (hb : ZZ b) {ι : Type} (s : Finset ι) (f : ι → PS R m d) :
    ev b (∏ x ∈ s, f x) = ∏ x ∈ s, ev b (f x) := by
  simp only [← LogPf.evHom_apply hb, map_prod]
theorem evpow {b : Fin m → Pt R n d} (hb : ZZ b) (f : PS R m d) (k : ℕ) : ev b (f ^ k) = ev b f ^ k := by
  simp only [← LogPf.evHom_apply hb, map_pow]
theorem ev1 {b : Fin m → Pt R n d} {x : Pt R m d} (hb : ZZ b) (hx : Z x) (f : PS R 1 d) :
    ev b (ev ![x] f) = ev ![ep b x] f := by
  rw [LogPf.ev_ev hb (show ZZ ![x] by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep))]
  congr 1; funext j; fin_cases j; rfl
theorem ev2 {b : Fin m → Pt R n d} {x y : Pt R m d} (hb : ZZ b) (hx : Z x) (hy : Z y) (f : PS R 2 d) :
    ev b (ev ![x, y] f) = ev ![ep b x, ep b y] f := by
  rw [LogPf.ev_ev hb (show ZZ ![x, y] by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep))]
  congr 1; funext j; fin_cases j <;> rfl
theorem ev3 {b : Fin m → Pt R n d} {x y z : Pt R m d} (hb : ZZ b) (hx : Z x) (hy : Z y) (hz : Z z)
    (f : PS R 3 d) : ev b (ev ![x, y, z] f) = ev ![ep b x, ep b y, ep b z] f := by
  rw [LogPf.ev_ev hb (show ZZ ![x, y, z] by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep))]
  congr 1; funext j; fin_cases j <;> rfl
theorem ep_pt {b : Fin m → Pt R n d} (hb : ZZ b) (j : Fin m) : ep b (pt R d j) = b j :=
  funext fun i => LogPf.ev_X hb j i
theorem ep_zero {b : Fin m → Pt R n d} (hb : ZZ b) : ep b (0 : Pt R m d) = 0 :=
  funext fun _ => evz hb
theorem ep_add (G : FGLaw R d) {b : Fin m → Pt R n d} {x y : Pt R m d} (hb : ZZ b) (hx : Z x) (hy : Z y) :
    ep b (G.add x y) = G.add (ep b x) (ep b y) := funext fun _ => ev2 hb hx hy _
theorem ep_comp1 (φ : Pt R 1 d) {b : Fin m → Pt R n d} {x : Pt R m d} (hb : ZZ b) (hx : Z x) :
    ep b (comp1 φ x) = comp1 φ (ep b x) := funext fun _ => ev1 hb hx _
section Law
variable (G : FGLaw R d) {x y z : Pt R n d}
variable {G} {O : Type} [CommRing O] (A : OAct O G)
end Law
section Act
variable {G : FGLaw R d} {O : Type} [CommRing O] (A : OAct O G)
end Act
end PositivityTheory.HtPt.Cb


