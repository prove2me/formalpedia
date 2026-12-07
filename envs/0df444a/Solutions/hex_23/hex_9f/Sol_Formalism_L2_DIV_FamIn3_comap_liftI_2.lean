-- Prove2me | solution 2 for Formalism.L2.DIV.FamIn3.comap_liftI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:22:42.001784+00:00
-- url     : https://prove2.me/submissions/b40a2a80-7294-427d-a32d-5dbae388b883

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_18.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
theorem solution {I0 Ty T T' : Type} {m : ℕ} (A3 : FamIn3 K G Pl0 I0 Ty T' m) (f : T → T') (t0 : T) (j : Fin m)
    (t : T) : (A3.comap f t0).liftI j t = A3.liftI j (f t) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
