-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwistAutProof.twistAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:24:11.454865+00:00
-- url     : https://prove2.me/submissions/2545768b-eb24-4833-a7a5-5f043aef7c68

import Mathlib
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d5.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistInverseIsoStatement
import Definitions.hex_e1.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistIsoNonemptyStatement
import Definitions.hex_cb.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ObjMapCompStatement
import Definitions.hex_b2.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistObjMapFunctorialStatement
import Definitions.hex_06.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistOkAllStatement
import Definitions.hex_55.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliTwistAutomorphismStatement
import Definitions.hex_7d.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliIsReducedStatement
import Definitions.hex_2b.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistAutHolds
import Theorems.hex_a7.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_TwistAutProof_eq_of_objMap
import Theorems.hex_53.hex_30.Thm_GlobalTheory_T_moduli_twist_automorphism
import Theorems.hex_74.hex_82.Thm_GlobalTheory_T_obj_map_comp
import Theorems.hex_7b.hex_c7.Thm_GlobalTheory_T_twist_inverse_iso
import Theorems.hex_db.hex_ab.Thm_GlobalTheory_T_twist_iso_nonempty
import Theorems.hex_2b.hex_95.Thm_GlobalTheory_T_twist_obj_map_functorial
import Theorems.hex_9c.hex_28.Thm_GlobalTheory_T_twist_ok_all
import Theorems.hex_e2.hex_f6.Thm_P2M_GlobalTheory_T_isReduced_moduli__6289bf34d348
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwistAutProof
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.TwistAutProof
theorem _root_.solution : TwistAut := by
  intro E _ _ _ H D l Xo g
  refine ⟨GlobalTheory.T.twist_iso_nonempty E H D g, fun a => ?_⟩
  have hred : IsReduced Xo.X := GlobalTheory.T.isReduced_moduli' E H D l Xo
  obtain ⟨a', hback⟩ := GlobalTheory.T.twist_inverse_iso E H D g a
  have h : TwOK Xo.univ g a := GlobalTheory.T.twist_ok_all E H D l _ (baseKA l) Xo.X Xo.s Xo.univ g a
  have h' : TwOK Xo.univ g.symm a' := GlobalTheory.T.twist_ok_all E H D l _ (baseKA l) Xo.X Xo.s Xo.univ g.symm a'
  obtain ⟨Φ, hΦ, ⟨m⟩⟩ := GlobalTheory.T.moduli_twist_automorphism E H D l Xo g a h
  obtain ⟨Ψ, hΨ, ⟨m'⟩⟩ := GlobalTheory.T.moduli_twist_automorphism E H D l Xo g.symm a' h'
  obtain ⟨back₁, back₂⟩ := hback l _ (baseKA l) Xo.X Xo.s Xo.univ

  have e₁ : Φ ≫ Ψ = 𝟙 Xo.X := by
    have k : TwOK (twistObj Xo.univ g a h) g.symm a' :=
      GlobalTheory.T.twist_ok_all E H D l _ (baseKA l) Xo.X Xo.s _ g.symm a'
    obtain ⟨n, -⟩ := GlobalTheory.T.twist_obj_map_functorial E H D l _ (baseKA l) Xo.X Xo.s Xo.X Xo.s _ _ Φ m g.symm a' h' k
    obtain ⟨n', -⟩ := GlobalTheory.T.obj_map_comp E H D l _ (baseKA l) Xo.X Xo.s Xo.X Xo.X Xo.s Xo.s _ _ _ Ψ Φ m' n
    obtain ⟨i⟩ := back₁ h k
    exact eq_of_objMap Xo Xo.s hred _ _ _ (by rw [Category.assoc, hΨ, hΦ]) (Category.id_comp _) n' i

  have e₂ : Ψ ≫ Φ = 𝟙 Xo.X := by
    have k : TwOK (twistObj Xo.univ g.symm a' h') g a :=
      GlobalTheory.T.twist_ok_all E H D l _ (baseKA l) Xo.X Xo.s _ g a
    obtain ⟨n, -⟩ := GlobalTheory.T.twist_obj_map_functorial E H D l _ (baseKA l) Xo.X Xo.s Xo.X Xo.s _ _ Ψ m' g a h k
    obtain ⟨n', -⟩ := GlobalTheory.T.obj_map_comp E H D l _ (baseKA l) Xo.X Xo.s Xo.X Xo.X Xo.s Xo.s _ _ _ Φ Ψ m n
    obtain ⟨i⟩ := back₂ h' k
    exact eq_of_objMap Xo Xo.s hred _ _ _ (by rw [Category.assoc, hΦ, hΨ]) (Category.id_comp _) n' i
  exact ⟨h, ⟨Φ, Ψ, e₁, e₂⟩, hΦ, ⟨m⟩⟩
end GlobalTheory.CompanionTheory.Ar.TwistAutProof
