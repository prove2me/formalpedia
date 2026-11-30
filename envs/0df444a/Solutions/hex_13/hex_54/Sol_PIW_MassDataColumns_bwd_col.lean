-- Prove2me | solution 1 for PIW.MassDataColumns.bwd_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:36:16.756366+00:00
-- url     : https://prove2.me/submissions/bd36e9db-9aa5-46b8-aa33-a074b6ae623d

import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
import Definitions.hex_3a.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjMulVecZero
import Theorems.hex_b5.hex_2e.Thm_PIW_MassDataColumns_secondProj_mulVec_zero
import Theorems.hex_76.hex_3b.Thm_PIW_MassDataColumns_crd_sum_smul
import Theorems.hex_52.hex_7c.Thm_PIW_MassDataColumns_bwd_coords
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_22.Thm_MassDataIdxSteps_imA_OEp_one
import Theorems.hex_ce.hex_da.Thm_MassDataIdxSteps_imA_inModP_Bg
import Theorems.hex_29.hex_ae.Thm_PIW_MassDataColumns_crd_mkVec
import Theorems.hex_7d.hex_d1.Thm_PIW_MassDataColumns_crd_osmul
import Theorems.hex_2f.hex_95.Thm_PIW_MassDataColumns_crd_sub
import Theorems.hex_96.hex_ed.Thm_PIW_MassDataColumns_eq_of_crd
import Theorems.hex_8d.hex_82.Thm_PIW_MassDataColumns_lat_of_crd
import Theorems.hex_76.hex_98.Thm_PIW_MassDataColumns_secondProj_mkVec_zero
import Theorems.hex_68.hex_2a.Thm_PIW_MassDataColumns_secondProj_weight_vector_zero
import Theorems.hex_9c.hex_99.Thm_PIW_MassDataColumns_unipotent_mem_localStabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (Idx D.R.rS D.R.k) (FpX X p))
set_option maxHeartbeats 1000000
namespace PIW.MassDataColumns
theorem _root_.solution (hLB : LatBasis X p θ (reindex₂ X p Q)) (hε : θ (epsP X p) = (1, 0))
    (hW : WClause X hb u p θ Q) (x : KvH X u p.1) (Bo : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p))
    (hYc : ∀ v, crd X p θ Q ((Ymat X u p x : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ v) =
      hEmb D.R.rS (Bo.map (algebraMap (Op X p) (FpX X p))) *ᵥ crd X p θ Q v) (i : Fin D.R.k)
    (hcol : ∀ j, i ≤ j → InG X p ((Bo j i : FpX X p) - if j = i then 1 else 0)) :
    InModP X p X.B.g ((Set.range fun b => PI.FinKW.vecV X.B.I p.1 (X.e0 b)) ∪
        (fun j' => PI.FinKW.vecV X.B.I p.1 (X.bw j')) '' {j' | j'.1 < i.1})
      (((((Amat X hb u p)⁻¹ * Ymat X u p x * Amat X hb u p : GL (Fin X.B.I.n) (TpX X p)) :
          Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) - 1) *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i)) := by
  classical
  set Am : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p) := (Amat X hb u p : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p))
    with hAm
  set y := (((((Amat X hb u p)⁻¹ * Ymat X u p x * Amat X hb u p : GL (Fin X.B.I.n) (TpX X p)) :
          Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) - 1) *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i)) with hy
  set F := Finset.univ.filter (fun j : Fin D.R.k => j.1 < i.1) with hF
  set z := Am *ᵥ y - ∑ j ∈ F, Bo j i • (Am *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw j)) with hz
  have hcrd : ∀ s, InG X p (crd X p θ Q z s) := by
    intro s
    rw [hz, crd_sub, Pi.sub_apply, crd_sum_smul]
    exact bwd_coords X hb u p θ Q hW x Bo hYc i hcol s
  choose yv hyv using hcrd
  set w' := mkVec X p θ Q (fun s => ((yv s : p.1.adicCompletionIntegers X.B.I.F) : FpX X p)) with hw'
  have hw'lat : w' ∈ latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :=
    lat_of_crd X p θ Q hLB w' (secondProj_mkVec_zero X p θ Q _) (fun s => by rw [hw', crd_mkVec]; exact (yv s).2)
  set gO : p.1.adicCompletionIntegers X.B.I.F := ((gOf p : ℕ) : p.1.adicCompletionIntegers X.B.I.F) with hgO
  have hpr2v : ∀ j, pr2 θ (PI.FinKW.vecV X.B.I p.1 (X.bw j)) = 0 := fun j => secondProj_weight_vector_zero X p θ hε j
  have hpr2y : pr2 θ y = 0 := secondProj_mulVec_zero X p θ _ _ (hpr2v i)
  have hpr2z : pr2 θ z = 0 := by
    rw [hz, map_sub, map_sum, secondProj_mulVec_zero X p θ _ _ hpr2y, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [LinearMap.map_smul_of_tower, secondProj_mulVec_zero X p θ _ _ (hpr2v j), smul_zero]
  have hzw : z = gO • w' := by
    apply eq_of_crd X p θ Q
    · rw [crd_osmul, hw', crd_mkVec]
      funext s
      rw [hyv s, Pi.smul_apply, smul_eq_mul, hgO]
      push_cast
      rfl
    · rw [hpr2z, LinearMap.map_smul_of_tower, hw', secondProj_mkVec_zero, smul_zero]
  have hK : HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (xuP X hb u p) ∈
      Kloc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := unipotent_mem_localStabilizer X hb u p
  have hKi := (Kloc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))).inv_mem hK
  have hlat : (((Amat X hb u p)⁻¹ : GL (Fin X.B.I.n) (TpX X p)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ w' ∈
      latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := (hKi w').1 hw'lat
  have hinv : ∀ v, (((Amat X hb u p)⁻¹ : GL (Fin X.B.I.n) (TpX X p)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ (Am *ᵥ v) = v := by
    intro v
    rw [hAm, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have hAz : (((Amat X hb u p)⁻¹ : GL (Fin X.B.I.n) (TpX X p)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ z =
      y - ∑ j ∈ F, Bo j i • PI.FinKW.vecV X.B.I p.1 (X.bw j) := by
    rw [hz, Matrix.mulVec_sub, hinv, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, hinv]
  have hmem : y - ∑ j ∈ F, Bo j i • PI.FinKW.vecV X.B.I p.1 (X.bw j) ∈
      Ideal.span {((gOf p : ℕ) : p.1.adicCompletionIntegers X.B.I.F)} •
        latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := by
    rw [← hAz, hzw, Matrix.mulVec_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hlat
  have hsp : ∑ j ∈ F, Bo j i • PI.FinKW.vecV X.B.I p.1 (X.bw j) ∈
      Submodule.span (p.1.adicCompletionIntegers X.B.I.F)
        {w | ∃ t ∈ OEp X p, ∃ s ∈ (Set.range fun b => PI.FinKW.vecV X.B.I p.1 (X.e0 b)) ∪
          (fun j' => PI.FinKW.vecV X.B.I p.1 (X.bw j')) '' {j' | j'.1 < i.1}, w = t • s} := by
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨1, imA_OEp_one X p, PI.FinKW.vecV X.B.I p.1 (X.bw j), Or.inr ⟨j, ?_, rfl⟩, (one_smul _ _).symm⟩
    rw [hF, Finset.mem_filter] at hj
    exact hj.2
  rw [imA_inModP_Bg]
  unfold InModP
  exact Submodule.mem_sup.2 ⟨_, hsp, _, hmem, add_sub_cancel _ _⟩
end PIW.MassDataColumns
