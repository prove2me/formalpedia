-- Prove2me | solution 1 for GlobalTheory.ExportPin.Model.zero_degree_of_pinFor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:55:10.504193+00:00
-- url     : https://prove2.me/submissions/d2f0f872-51eb-402f-8c43-238470cfdb16

import Mathlib
import Definitions.hex_05.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HeckePin
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
import Definitions.hex_ac.hex_48.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ExistsIsHeckeSetting
import Definitions.hex_9c.hex_df.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ZeroDegreeOfPinFor
import Theorems.hex_7e.hex_f8.Thm_GlobalTheory_ExportPin_Model_hkFR_of_smul
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ExportPin_Model_j_injective
import Theorems.hex_85.hex_b2.Thm_GlobalTheory_HeckeParts_isHeckeElt_one
import Theorems.hex_c5.hex_ef.Thm_GlobalTheory_HeckeTieCompare_scalar_eq
import Theorems.hex_c6.hex_11.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RationalHeckeScalars_readAs_id
import Theorems.hex_11.hex_e2.Thm_GlobalTheory_MovedIdem_exists_isIdemAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.IndefR.NX Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportPin GlobalTheory.ExportPin.Model
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  (Rl : RealDat3 D A3 Ks) (cG : Formalism.L2.DIV.G0 Rl.Pg D.R.r ≃* G0g D.nd) (S : RatDat D.ntw) (Y : NExpRealS Rl cG S)
set_option synthInstance.maxHeartbeats 400000
theorem solution (hU : Rl.toRealDat.LUnif) (hW : Rl.toRealDat.models_HW) (hC : Covered Rl)
    (hk : ∀ i j b, ℕ → PlE D.host → Module.End (FractionRing (D.ntw.O i)) (D.nexp.Fm i j b)) (hp : PinFor Rl cG S Y hk)
    (f : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j))
    (hs : ∀ j, 1 ≤ j → j ≤ D.R.m → HeckeStabR S j (f j)) (hf : Reads Rl cG S Y f)
    (i : D.ntw.Tw) (P : PlE D.host) (hP : P ∉ D.ntw.S0 i) (hsp : Formalism.BasicNotions.IsSplitPl D.host P)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (b : Bool) (x : D.nexp.Fm i j b) : hk i j b 0 P x = x := by
  have ho := hC i P hP hsp
  have e1 : f j 0 P = 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    let i' : Fin D.R.m := ⟨n, h2⟩
    obtain ⟨e, he⟩ := GlobalTheory.MovedIdem.exists_isIdemAt P ho.1
    obtain ⟨ϖ, p1, p2⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self P.asIdeal P.ne_bot P.isPrime.ne_top 2 le_rfl)
    have hd : Bridge.IsDC (levG (Wc D i') (Rl.βW i') (Rl.datWp i' Rl.triv)) 1 {1} := by
      refine ⟨fun a ha => ⟨1, 1, by simpa using ha⟩, ?_⟩
      rintro g ⟨k₁, k₂, rfl⟩
      refine ⟨1, ⟨Finset.mem_singleton_self _, ?_⟩, fun a ha => Finset.mem_singleton.1 ha.1⟩
      simpa using mul_mem k₁.2 k₂.2
    ext y
    have q := hf i' 0 P hsp ho (Nat.zero_le _) 1 {1} ⟨e, ϖ, he, p1, p2, GlobalTheory.HeckeParts.isHeckeElt_one _ he.1 ϖ⟩ hd y
    have q' := GlobalTheory.IndefiniteRowSideFullHecke.RationalHeckeScalars.readAs_id Rl.toRealDat i' P ((Y.fi i').e y)
    rw [GlobalTheory.HeckeTieCompare.scalar_eq Rl.toRealDat] at q
    exact (Y.fi i').e.injective (j_injective Rl hU i' _ ((hW i' _).1 (q.trans q'.symm)))
  obtain ⟨u, hu⟩ := hp f hs hf
  have := hu i j b h1 h2 0 P x hP hsp (Nat.zero_le _)
  rw [pow_zero, one_smul, (hkFR_of_smul S i j b (hs j h1 h2) 0 P).2 e1] at this
  exact (Y.eF i j b h1 h2).injective this
