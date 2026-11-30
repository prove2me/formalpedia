-- Prove2me | solution 1 for PositivityTheory.Xgp.c_fm_exists_flags_dualflag.isExtOver_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:38:20.50104+00:00
-- url     : https://prove2.me/submissions/dc32ba9a-dd9a-4114-8e63-2fc092cf297b

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_e3.hex_1e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsDualflag
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_fm_exists_flags_dualflag
namespace PositivityTheory.Xgp.c_fm_exists_flags_dualflag
theorem _root_.solution (Ω G V : Type) [Field Ω] [Field G] [Algebra Ω G] [AddCommGroup V] [Module Ω V] :
    IsExtOver (algebraMap Ω G) (TensorProduct.mk Ω G V 1).toAddMonoidHom := by
  refine ⟨fun a e => ?_, fun n b hb => ?_⟩
  · show (1 : G) ⊗ₜ[Ω] (a • e) = algebraMap Ω G a • ((1 : G) ⊗ₜ[Ω] e)
    rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, smul_eq_mul, mul_one,
      Algebra.algebraMap_eq_smul_one]
  · classical
    have hb' : LinearIndependent Ω b := hb
    have hs := hb'.linearIndepOn_id
    let Bs := Module.Basis.extend hs
    let f : Fin n → hs.extend (Set.range b).subset_univ := fun k => ⟨b k, hs.subset_extend _ ⟨k, rfl⟩⟩
    have hinj : Function.Injective f := fun x y hxy =>
      hb'.injective (by simpa only [f, Subtype.mk.injEq] using hxy)
    have hli := (Bs.baseChange G).linearIndependent.comp f hinj
    convert hli using 1
    all_goals try (funext k; simp only [Function.comp_apply, Module.Basis.baseChange_apply, Bs, f,
      Module.Basis.extend_apply_self])
    all_goals rfl
end PositivityTheory.Xgp.c_fm_exists_flags_dualflag
