-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.liftOnto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:36:05.57335+00:00
-- url     : https://prove2.me/submissions/e60f8af9-16ae-4cf2-80c7-27b1d6950e87

import Mathlib
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Theorems.hex_3c.hex_44.Thm_Formalism_L2_SG_Pf_Act_lequiv_isom
import Theorems.hex_41.hex_10.Thm_Formalism_L2_SG_Pf_Act_lequiv_e
import Theorems.hex_f6.hex_cc.Thm_Formalism_L2_SG_Pf_Act_lmap_perp
import Theorems.hex_6d.hex_6d.Thm_Formalism_L2_SG_Pf_Act_latSpan_le_span
import Theorems.hex_c7.hex_76.Thm_Formalism_L2_SG_Pf_Act_gmap_lequiv
import Theorems.hex_4e.hex_1d.Thm_Formalism_L2_SG_Pf_Act_flagG_ext
import Theorems.hex_d1.hex_3a.Thm_Formalism_L2_SG_Pf_Act_frame_witt
import Theorems.hex_ea.hex_b7.Thm_Formalism_L2_SG_Pf_Act_mk_eq_of_eqv
import Theorems.hex_5e.hex_1b.Thm_Formalism_L2_SG_Pf_Act_mapLF_eq
import Theorems.hex_a8.hex_e6.Thm_P2M_Formalism_L2_SG_Pf_Act_rowLat_map__f0bb2d4556cf
import Theorems.hex_22.hex_48.Thm_Formalism_L2_SG_Pf_gmap_apply_mem
import Theorems.hex_b4.hex_69.Thm_Formalism_L2_SG_Pf_gmap_mul_sat
import Theorems.hex_f1.hex_b6.Thm_Formalism_L2_SG_Pf_gmap_one_sat
import Theorems.hex_0e.hex_77.Thm_P2M_Formalism_L2_SG_Pf_Xa_r__bfda22a3310e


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution (hLI : ∀ (β : (VS D).V ≃ₗ[D.host.E] (VS D).V), β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT →
      ∀ Λ : Submodule (𝓞 D.host.E) (VS D).V,
        (Λ ∈ Formalism.HermitianLatticesTheory.genus (VS D).hT (VS D).L0 → Formalism.HermitianLatticesTheory.gmap β Λ ∈ Formalism.HermitianLatticesTheory.genus (VS D).hT (VS D).L0) ∧
        (Submodule.IsLattice D.host.E Λ → Submodule.IsLattice D.host.E (Formalism.HermitianLatticesTheory.gmap β Λ)) ∧
        (Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ → Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT (Formalism.HermitianLatticesTheory.gmap β Λ)))
    (hRP : ∀ n : (VS D).V ≃ₗ[D.host.E] (VS D).V, n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT → ∃ x : X.B.I.GA, RatLink X x n)
    (Y : Full X) (u u' : D.what₂.Word) (hTR : ToTermRel X u u' (X.Fu u) (X.Fu u')) :
    LiftOnto X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') := by
  rintro ⟨Λ, hΛ, cls⟩
  obtain ⟨⟨⟨fl, zt⟩, hPD⟩, rfl⟩ := Quot.exists_rep cls
  obtain ⟨⟨hzΛ, hzt⟩, hAdm, hOK⟩ := hPD
  change zt = fl.z at hzt
  subst hzt
  have hT0 : ((Tu D u' : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (D.mem u').A.T_prime.ne_zero
  obtain ⟨γ0, hγ0, hγe, hγz⟩ := frame_witt hT0 (X.Fu u') fl
  obtain ⟨hgen, ⟨hlat, hun, -, -⟩, -⟩ := (Y.rowsOK u).1 Λ hΛ
  have hrow1 : IsRowLat D fl Λ := ⟨hgen, ⟨hlat, hun, ⟨hzΛ, rfl⟩, hOK.1⟩, hOK.2⟩
  have hrow2 := rowLat_map' hLI γ0⁻¹ (inv_mem hγ0) fl Λ hrow1
  have hflag : Formalism.L2.SG.Saturated.mapFlag γ0⁻¹ (inv_mem hγ0) fl = X.Fu u' := by
    refine flagG_ext (funext fun a => ?_) ?_
    · show γ0.symm (fl.e a) = (X.Fu u').e a
      rw [← hγe a, LinearEquiv.symm_apply_apply]
    · show γ0.symm fl.z = (X.Fu u').z
      rw [← hγz, LinearEquiv.symm_apply_apply]
  rw [hflag] at hrow2
  obtain ⟨Λ', ⟨hΛ'm, δ, ⟨hδi, hδX, hδz⟩, hδΛ⟩, -⟩ := (Y.rowsOK u').2 _ hrow2
  obtain ⟨f, L, hff, hef, hLp, hzL, hsplit⟩ := Y.split u' Λ' hΛ'm
  have hee := (X.Fu u').e_iso
  obtain ⟨-, ⟨-, hunΛ', -, -⟩, hXΛ'⟩ := (Y.rowsOK u').1 Λ' hΛ'm
  obtain ⟨-, -, hXΛ''⟩ := hrow2
  have hXX : ((X.Fu u').X).map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = (X.Fu u').X := by
    rw [← Xa_r' (X.Fu u')]; exact hδX _
  have hXd : ∀ x ∈ Submodule.span D.host.E (Set.range (X.Fu u').e),
      δ x ∈ Submodule.span D.host.E (Set.range (X.Fu u').e) := fun x hx => by
    change δ x ∈ (X.Fu u').X
    rw [← hXX]
    exact Submodule.mem_map_of_mem hx
  have hXs : ∀ x ∈ Submodule.span D.host.E (Set.range (X.Fu u').e),
      δ.symm x ∈ Submodule.span D.host.E (Set.range (X.Fu u').e) := fun x hx => by
    change x ∈ (X.Fu u').X at hx
    rw [← hXX, Submodule.mem_map_equiv] at hx
    exact hx
  have hlatΛ' : latSpan (aaS D) (X.Fu u').e ≤ Λ' := by
    rw [hsplit]; exact le_sup_left.trans le_sup_left

  have hXLam : ∀ x ∈ latSpan (aaS D) (X.Fu u').e, x ∈ XLam Λ' (lf D (X.Fu u')) := fun x hx =>
    ⟨hlatΛ' hx, latSpan_le_span _ _ x hx⟩
  have hδ1 : ∀ x ∈ latSpan (aaS D) (X.Fu u').e, δ.symm x ∈ Λ' := fun x hx => by
    have h1 : x ∈ XLam (Formalism.HermitianLatticesTheory.gmap γ0⁻¹ Λ) (lf D (X.Fu u')) :=
      (hXΛ'.trans hXΛ''.symm).le (hXLam x hx)
    have h2 : x ∈ Formalism.HermitianLatticesTheory.gmap δ Λ' := by rw [hδΛ]; exact h1.1
    rwa [mem_gmap_iff] at h2
  have hδ2 : ∀ x ∈ latSpan (aaS D) (X.Fu u').e, δ.symm.symm x ∈ Λ' := fun x hx => by
    rw [LinearEquiv.symm_symm]
    have hx' := hXLam x hx
    have h1 : δ x ∈ XLam (Formalism.HermitianLatticesTheory.gmap γ0⁻¹ Λ) (lf D (X.Fu u')) := by
      refine ⟨?_, hXd x hx'.2⟩
      rw [← hδΛ]
      exact (gmap_apply_mem δ Λ' x).2 hx'.1
    exact ((hXΛ''.trans hXΛ'.symm).le h1).1
  let a := lequiv hee hff hef (δ := δ.symm) (inv_mem hδi) hXs
  have ha : Formalism.HermitianLatticesTheory.gmap a Λ' = Λ' :=
    gmap_lequiv hee hff hef (inv_mem hδi) hXs (aaS D) hsplit hLp hunΛ' hδ1 hδ2
  let γ := γ0 * δ * a
  have hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT :=
    mul_mem (mul_mem hγ0 hδi) (lequiv_isom hee hff hef (inv_mem hδi) hXs)
  have hγΛ : Formalism.HermitianLatticesTheory.gmap γ Λ' = Λ := by
    rw [gmap_mul_sat, gmap_mul_sat, ha, hδΛ, ← gmap_mul_sat, mul_inv_cancel, gmap_one_sat]
  have hγe' : ∀ b, γ ((X.Fu u').e b) = fl.e b := fun b => by
    show γ0 (δ (a ((X.Fu u').e b))) = fl.e b
    rw [show a ((X.Fu u').e b) = δ.symm ((X.Fu u').e b) from lequiv_e hee hff hef (inv_mem hδi) hXs b,
      LinearEquiv.apply_symm_apply, hγe]
  have hγz' : γ (X.Fu u').z = fl.z := by
    show γ0 (δ (a (X.Fu u').z)) = fl.z
    rw [show a (X.Fu u').z = (X.Fu u').z from lmap_perp _ (hLp _ hzL), hδz, hγz]
  have hmap := mapLF_eq hγ (X.Fu u') fl hγe' hγz'
  obtain ⟨x, hx⟩ := hRP γ hγ
  have hPD' : TermDef.PD D Λ (lf D (X.Fu u)) u' (mapLF γ (lf D (X.Fu u'))) :=
    (congrArg (TermDef.PD D Λ (lf D (X.Fu u)) u') hmap).mpr ⟨⟨hzΛ, rfl⟩, hAdm, hOK⟩
  let p : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ' := ⟨(x, γ), hx, hγ, hγΛ, hPD'⟩
  refine ⟨⟨Λ, hΛ, Λ', hΛ'm, Quot.mk _ p⟩, ?_⟩
  have h1 := mk_eq_of_eqv hTR (Quot.eqvGen_exact (Quot.out_eq (Quot.mk (GRel X u u' (X.Fu u) (X.Fu u') Λ Λ') p)))
  show TermDef.Term.mk Λ hΛ _ = TermDef.Term.mk Λ hΛ _
  congr 1
  refine h1.trans ?_
  exact congrArg (Quot.mk _) (Subtype.ext hmap)
end Formalism.L2.SG.Pf.Act
