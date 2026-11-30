-- Prove2me | solution 1 for Sensitivity213981Formal.Certificates.Endpoint22ReachChecks104
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T03:43:22.709985+00:00
-- url     : https://prove2.me/submissions/41cd82fd-c2f8-4699-8d5f-abee5c68f22a

import Definitions.hex_c7.hex_b7.Def_Sensitivity213981Formal_Contract_Endpoint22ReachChecks104
import Definitions.hex_49.hex_92.Def_Sensitivity213981Formal_Endpoint22ReachChecks104
import Definitions.hex_fe.hex_8c.Def_Sensitivity213981Formal_Endpoint22ReachChoices
import Definitions.hex_9b.hex_f5.Def_Sensitivity213981Formal_Endpoint22ReachPlans001
import Definitions.hex_51.hex_0b.Def_Sensitivity213981Formal_Endpoint22ReachPlans005
import Definitions.hex_90.hex_b6.Def_Sensitivity213981Formal_Endpoint22ReachPlans016
import Definitions.hex_0a.hex_36.Def_Sensitivity213981Formal_Endpoint22ReachPlans035
import Definitions.hex_a9.hex_ef.Def_Sensitivity213981Formal_Endpoint22ReachPlans058
import Definitions.hex_2d.hex_e6.Def_Sensitivity213981Formal_Endpoint22ReachPlans072
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_65.hex_73.Def_Sensitivity213981Formal_RelaxedReachableSearch
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


namespace Sensitivity213981Formal
section
/- Shared suffix bitsets retain every degree completion. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 200000
namespace ThreeBoundRelaxedReachable
open ThreeBoundQ3 ThreeBoundRelaxed ThreeBoundRelaxedCompiled
open ThreeBoundRelaxedPacked (Tree fastKey)





















theorem valid_step (cs : List State) (bits : ℕ) (tail : Plan) (ht : tail.Valid)
    (h : localCheck cs bits tail.bits=true) : (Plan.step cs bits tail).Valid := by
  refine ⟨ht,?_⟩
  intro s hs
  have hh := List.all_eq_true.mp h s hs
  have hh' : decide (0≤ point s)=true ∧
      decide (((tail.bits <<< (point s).toNat) &&& bits)=tail.bits <<< (point s).toNat)=true := by
    simpa only [Bool.and_eq_true] using hh
  exact ⟨of_decide_eq_true hh'.1,of_decide_eq_true hh'.2⟩























theorem frontier_check (tree : Tree) (d : ℕ) (j : Job) :
    (j.frontier d).all (Job.check tree)=j.check tree := by
  induction d generalizing j with
  | zero => simp [Job.frontier]
  | succ d ih =>
      cases j with
      | mk p pre previous remaining =>
          cases p with
          | done => simp [Job.frontier]
          | step cs bits tail =>
              simp only [Job.frontier,Job.check,Plan.run]
              split_ifs with h
              · rw [List.all_flatMap]
                apply congrArg (fun f=>cs.all f)
                funext s
                split_ifs with hp
                · exact ih _
                · rfl
              · rfl

theorem check_of_frontier (tree : Tree) (d : ℕ) (j : Job) (jobs : List Job)
    (he : j.frontier d=jobs) (h : jobs.all (Job.check tree)=true) : j.check tree=true := by
  rw [← he,frontier_check] at h
  exact h















end ThreeBoundRelaxedReachable


end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)

theorem valid0 : plan0.Valid := by trivial










































































































































































































































































































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)





































































theorem valid131 : plan131.Valid := valid_step _ _ _ valid0 (by decide +kernel)


























































































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)





















































































































































































theorem valid571 : plan571.Valid := valid_step _ _ _ valid131 (by decide +kernel)










end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)







































































theorem valid1572 : plan1572.Valid := valid_step _ _ _ valid571 (by decide +kernel)
























































































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)

















































































theorem valid3401 : plan3401.Valid := valid_step _ _ _ valid1572 (by decide +kernel)














































































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)





































































































































theorem valid5635 : plan5635.Valid := valid_step _ _ _ valid3401 (by decide +kernel)


























































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)



























































































































theorem valid6974 : plan6974.Valid := valid_step _ _ _ valid5635 (by decide +kernel)




































































end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundEndpoint22Reachable
open ThreeBoundRelaxedReachable ThreeBoundRelaxed
open ThreeBoundRelaxedCompiled (Int3)
open ThreeBoundEndpoint22Packed (tree)
theorem t6_856choices : plan6974.choices=[3,3,6,6,7,7].map (options 6 4) := by rfl


theorem t6_856part0 : t6_856jobs0.all (Job.check tree)=true := by decide +kernel

theorem t6_856part1 : t6_856jobs1.all (Job.check tree)=true := by decide +kernel

theorem t6_856part2 : t6_856jobs2.all (Job.check tree)=true := by decide +kernel

theorem t6_856part3 : t6_856jobs3.all (Job.check tree)=true := by decide +kernel

theorem t6_856part4 : t6_856jobs4.all (Job.check tree)=true := by decide +kernel

theorem t6_856part5 : t6_856jobs5.all (Job.check tree)=true := by decide +kernel

theorem t6_856part6 : t6_856jobs6.all (Job.check tree)=true := by decide +kernel

theorem t6_856part7 : t6_856jobs7.all (Job.check tree)=true := by decide +kernel

theorem t6_856part8 : t6_856jobs8.all (Job.check tree)=true := by decide +kernel

theorem t6_856frontier : t6_856root.frontier 3=t6_856jobs := by rfl
theorem t6_856all : t6_856jobs.all (Job.check tree)=true := by
  simp only [t6_856jobs,List.all_append,List.all_nil,t6_856part0,t6_856part1,t6_856part2,t6_856part3,t6_856part4,t6_856part5,t6_856part6,t6_856part7,t6_856part8,Bool.and_self]
theorem t6_856checked : Checked tree [3,3,6,6,7,7] := by
  refine ⟨plan6974,valid6974,t6_856choices,?_⟩
  exact check_of_frontier tree 3 t6_856root t6_856jobs t6_856frontier t6_856all
end ThreeBoundEndpoint22Reachable

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution : Sensitivity213981Formal.Contracts.Endpoint22ReachChecks104 :=
  ⟨Sensitivity213981Formal.ThreeBoundEndpoint22Reachable.t6_856checked⟩
