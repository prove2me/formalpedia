-- Prove2me | solution 3 for UpperTheory.Lit.Drps.cS_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:37:41.032488+00:00
-- url     : https://prove2.me/submissions/2082a51c-805d-4fc5-8b18-3e45172206fa

import Mathlib
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_76.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankDpstUnramifiedLeDimRepresentation
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_60.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_LinearIndepOnOfInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module GlobalTheory.Pst
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Drps
variable {l : ℕ} [Fact l.Prime]
variable {S : Type} [CommRing S] [Algebra ℚ_[l] S] {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
  {d : ℕ} (b : Basis (Fin d) ℚ_[l] V)
theorem solution (i : Fin d) (v : V) (s : S) : cS b i (v ⊗ₜ s) = b.coord i v • s := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold b.coord; first | rfl | omega | ring | norm_num | simp_all | grind)
