-- Prove2me | Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
-- name    : Formalism_LocalToGlobal_Columns_HermOwed
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T04:53:23.316023+00:00
-- url     : https://prove2.me/theorems/4bbb3c7f-3c32-5d52-b832-a21b8e6aeb12
-- title:
--   Herm Owed
-- statement:
--   Definitions and structural lemmas for Herm Owed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HermOwed.lean

import Definitions.hex_ec.hex_1f.Def_Formalism_LocalToGlobal_Columns_ValuationPosIffMemSeen
import Definitions.hex_65.hex_7c.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualEqStd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_b9.hex_79.Thm_Formalism_L2_Col_coordLattice_selfDual_eq_std
import Theorems.hex_53.hex_c0.Thm_Formalism_L2_Col_coordLattice_selfDual_zero
import Theorems.hex_70.hex_b9.Thm_Formalism_L2_Col_levPack_base
import Theorems.hex_54.hex_78.Thm_Formalism_L2_Col_stdTied
import Theorems.hex_a1.hex_fa.Thm_Formalism_L2_Col_th_seen
import Theorems.hex_9d.hex_21.Thm_Formalism_L2_Col_tieFv_mk
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)
structure AtTOwed (hS : SpStd d.toColBase) (hH : HostHyp d) where
  disc : ∀ u, AtTDisc (d.colRec a) u
  moves : ∀ u, AtTMoves (atTTied a hH u) (fun i hi => levelAgreement a hS hH u i hi)
  xp : ∀ u, AtTXp (atTTied a hH u) (fun i hi => levelAgreement a hS hH u i hi)
def hermAtT (hS : SpStd d.toColBase) (hH : HostHyp d) (O : AtTOwed a hS hH) (u : d.what₂.Word) :
    CH.AtT (d.colRec a) u (tieEV d.sp.cm d.hX d.hPr u) (fun v => tieFv d.sp.cm d.hX d.hPr u v) :=
  atTOf (atTTied a hH u) (fun i hi => levelAgreement a hS hH u i hi) (fun v => tieFv d.sp.cm d.hX d.hPr u v)
    (fun v x => tieFv_mk d.sp.cm d.hX d.hPr u v x) (th_seen a hH u) (O.disc u) (O.moves u) (O.xp u)
section Asm
variable (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (hK : LocalLevelIsKOneEverywhere d) (S : GSplit (Pr := d.Pr) d.sp.cm) (hI : IwAll d S)
  (O : AtTOwed a hS hH)
theorem cofTied : CH.CofTied (d.colRec a) (hermCols a hS hP hK S hI) (hermAtT a hS hH O) := by
  intro u
  show (d.piT d.u₀ : d.host.E) / (d.piT u : d.host.E) * (d.piT u : d.host.E) = (d.piT d.u₀ : d.host.E)
  exact div_mul_cancel₀ _ (basePi_of_ok d.hX d.hPr u).coe_ne_zero
theorem baseTied : CH.BaseTied (d.colRec a) (hermCols a hS hP hK S hI) (hermAtT a hS hH O) := by
  intro u pb hpb
  have hpb' : algebraMap (𝓞 d.X.E) d.X.E pb = star (algebraMap (𝓞 d.X.E) d.X.E (d.Pr.piT u)) := by
    rw [att_star_eq]
    exact hpb
  refine ⟨?_, fun i h1 hm => ?_⟩
  · rw [coordLattice_selfDual_zero hS]
    exact levPack_base d.sp.cm d.hX d.hPr d.σ₀ u (d.lev 0) _ _ _ _ (hK u 0) (hCrd0 hS u) pb hpb'
  · rw [coordLattice_selfDual_eq_std hS i hm]
    exact levPack_base d.sp.cm d.hX d.hPr d.σ₀ u (d.lev i) _ _ _ _ (hK u i) (hCrd hS u i hm) pb hpb'
structure HermOwed where
  levelZeroCompatibility : CH.Lev0Tied (d.colRec a) (hermCols a hS hP hK S hI) (hermAtT a hS hH O)
  ad : CH.AdTied (d.colRec a) (hermCols a hS hP hK S hI) (hermAtT a hS hH O)
  piG : CH.PiGConst (d.colRec a) (hermCols a hS hP hK S hI) (hermAtT a hS hH O) levelZeroCompatibility
  stabMap : CH.StabMapTied (d.colRec a) (hermCols a hS hP hK S hI) (hermAtT a hS hH O)
  fvI : CH.FvStepTied (d.colRec a) (hermCols a hS hP hK S hI) (hermAtT a hS hH O)
def colsHerm (W : HermOwed a hS hH hP hK S hI O) : CH.ColsHerm (d.colRec a) where
  base := hermCols a hS hP hK S hI
  atT := hermAtT a hS hH O
  levelZeroCompatibility := W.levelZeroCompatibility
  ad := W.ad
  cof := cofTied a hS hH hP hK S hI O
  piG := W.piG
  stabMap := W.stabMap
  fvI := W.fvI
  std := stdTied a hS
  baseL := baseTied a hS hH hP hK S hI O
end Asm
end Formalism.L2.Col


