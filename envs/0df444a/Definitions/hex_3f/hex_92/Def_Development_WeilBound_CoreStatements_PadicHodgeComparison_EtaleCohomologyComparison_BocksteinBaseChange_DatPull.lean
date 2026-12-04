-- Prove2me | Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:47:43.597217+00:00
-- url     : https://prove2.me/theorems/3f9286b8-4248-5551-86ee-34b0ac561f0e
-- title:
--   Dat Pull
-- statement:
--   Definitions and structural lemmas for Dat Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/DatPull.lean

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_55.hex_29.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsPhi
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
import Theorems.hex_8d.hex_3d.Thm_CrystallineSemistableComparison_SH_red_gal
import Theorems.hex_79.hex_4b.Thm_CrystallineSemistableComparison_SH_red_phi
import Theorems.hex_4b.hex_34.Thm_CrystallineSemistableComparison_SH_red_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge GlobalTheory.LogCris
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace Model
abbrev L (M : Model l K) (k : Bool) (n : ℕ) : (B.bs l k n).Fun := B.Lc (B.schFn M.p) (okToOC l K) k n
abbrev Hc (M : Model l K) (k : Bool) (n j : ℕ) : Type 1 := B.Hc (B.schFn M.p) (okToOC l K) k n j
abbrev HS (M : Model l K) (k : Bool) (j : ℕ) : Sys.{1} (Acris l) := B.HcSys (B.schFn M.p) (okToOC l K) k j
def galH (M : Model l K) (k : Bool) (j : ℕ) (σ : Gal(PadicAlgCl l/K)) : Sys.Hom (M.HS k j) (M.HS k j) (ACris.galCris σ) where
  f n := B.galHc _ _ σ (galOC_okToOC σ) k n j
  comm n x := SH.red_gal _ _ σ _ k n j x
def phiH (M : Model l K) (j : ℕ) : Sys.Hom (M.HS true j) (M.HS true j) (ACris.phi ℂ_[l] l) where
  f n := B.phiHc _ _ n j
  comm n x := SH.red_phi _ _ n j x
def pullH {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (k : Bool) (j : ℕ) :
    Sys.Hom (N.HS k j) (M.HS k j) (RingHom.id _) where
  f n := B.pullHc _ (B.schMap u hu) k n j
  comm n x := SH.red_pull _ _ k n j x
def HA (M : Model l K) (k : Bool) : GAlg (Acris l) K.fixingSubgroup :=
  limAlg (M.HS k) (σ := fun g => ACris.galCris (IntermediateField.fixingSubgroupEquiv K g))
    (fun j g => M.galH k j (IntermediateField.fixingSubgroupEquiv K g)) (fun n => CH.oneH (B.OcA (B.schFn M.p) (okToOC l K) k n))
    (fun n _ _ x y => (CH.mulP (B.OcA (B.schFn M.p) (okToOC l K) k n)).cup rfl x y)
end Model
def dat (Amp : ∀ M : Model l K, E.LineData M.X → Prop) : Dat (per l K) where
  Ch M := {D : E.LineData M.X // Amp M D}
  Mo _ _ _ _ := PUnit
  A {M} _ := M.MA
  phiA {M} _ j := (M.phiS j).lim.toAddMonoidHom
  pullA {_ _ u hu _ _} _ j := (Model.pullS u hu j).lim
  c1A {M} D y := E.IsFirstChernClassOfLineBundle M.p (okToOC l K) D.1 (show (M.MS 2).lim from y).1
  H {M} _ := M.HA false
  fil {M} _ j r x := ∀ n, (show (M.HS false j).lim from x).1 n ∈ B.HcFil (B.schFn M.p) (okToOC l K) false n r j
  c1H {M} D x := B.IsFirstChernFamily M.p D.1 (okToOC l K) false (show (M.HS false 2).lim from x).1
  pullH {_ _ u hu _ _} _ j := (Model.pullH u hu false j).lim.toAddMonoidHom
  H' {M} _ := (M.HA true).toGMod
  phi' {M} _ j := (M.phiH j).lim.toAddMonoidHom
def datPull (Amp : ∀ M : Model l K, E.LineData M.X → Prop) {M N : Model l K} {u : M.X ⟶ N.X} {hu : u ≫ N.p = M.p}
    {a : (dat Amp).Ch M} {b : (dat Amp).Ch N} (_ : (dat Amp).Mo u hu a b) (j : ℕ) : ((dat Amp).H' b).N j →+ ((dat Amp).H' a).N j :=
  (Model.pullH u hu true j).lim.toAddMonoidHom
end CrystallineSemistableComparison


